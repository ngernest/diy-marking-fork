module Hazelnut = Hazelnut_lib.Hazelnut;

module TypCtx = Map.Make(String);

// =====================================================================
// QCheck generators and property-based tests for the marked lambda
// calculus metatheory.
//
// All properties pass vacuously when the implementation raises
// Unimplemented, so these tests can be run at any stage of the
// implementation to detect regressions once a function is filled in.
// =====================================================================

let gen_htyp: QCheck.Gen.t(Hazelnut.Htyp.t) = {
  let open QCheck.Gen;
  sized(
    fix((self, n) =>
      if (n <= 0) {
        oneof([pure(Hazelnut.Htyp.Num), pure(Hazelnut.Htyp.Hole)]);
      } else {
        frequency([
          (3, pure(Hazelnut.Htyp.Num)),
          (3, pure(Hazelnut.Htyp.Hole)),
          (
            2,
            {
              let sub = self(n / 2);
              map2((t1, t2) => Hazelnut.Htyp.Arrow(t1, t2), sub, sub);
            },
          ),
        ]);
      }
    ),
  );
};

let gen_varname: QCheck.Gen.t(string) = {
  let open QCheck.Gen;
  oneofl(["x", "y", "z", "f", "g"]);
};

let gen_hexp =
    (ctx: list((string, Hazelnut.Htyp.t)))
    : QCheck.Gen.t(Hazelnut.Hexp.t) => {
  let open QCheck.Gen;
  let vars = List.map(((x, _)) => x, ctx);
  sized(
    fix((self, n) =>
      if (n <= 0) {
        let leaves =
          [
            (3, map(n => Hazelnut.Hexp.NumLit(n), small_nat)),
            (2, pure(Hazelnut.Hexp.EHole)),
          ]
          @ (
            switch (vars) {
            | [] => []
            | _ => [(3, map(x => Hazelnut.Hexp.Var(x), oneofl(vars)))]
            }
          );
        frequency(leaves);
      } else {
        let sub = self(n / 2);
        let branches =
          [
            (3, map(n => Hazelnut.Hexp.NumLit(n), small_nat)),
            (2, pure(Hazelnut.Hexp.EHole)),
            (2, map2((e1, e2) => Hazelnut.Hexp.Plus(e1, e2), sub, sub)),
            (2, map2((e1, e2) => Hazelnut.Hexp.Ap(e1, e2), sub, sub)),
            (
              1,
              map2(
                (e, t) => Hazelnut.Hexp.Asc(e, t),
                sub,
                gen_htyp,
              ),
            ),
            (
              1,
              map3(
                (x, t, e) => Hazelnut.Hexp.Lam(x, t, e),
                gen_varname,
                gen_htyp,
                sub,
              ),
            ),
          ]
          @ (
            switch (vars) {
            | [] => []
            | _ => [(3, map(x => Hazelnut.Hexp.Var(x), oneofl(vars)))]
            }
          );
        frequency(branches);
      }
    ),
  );
};

let gen_ztyp_from_htyp: QCheck.Gen.t((Hazelnut.Ztyp.t, Hazelnut.Htyp.t)) = {
  let open QCheck.Gen;
  let rec go = (t: Hazelnut.Htyp.t): QCheck.Gen.t(Hazelnut.Ztyp.t) =>
    switch (t) {
    | Hazelnut.Htyp.Arrow(t1, t2) =>
      frequency([
        (2, pure(Hazelnut.Ztyp.Cursor(t))),
        (1, map(zt1 => Hazelnut.Ztyp.LArrow(zt1, t2), go(t1))),
        (1, map(zt2 => Hazelnut.Ztyp.RArrow(t1, zt2), go(t2))),
      ])
    | _ => pure(Hazelnut.Ztyp.Cursor(t))
    };
  let* t = gen_htyp;
  let+ zt = go(t);
  (zt, t);
};

let gen_zexp_from_hexp: QCheck.Gen.t((Hazelnut.Zexp.t, Hazelnut.Hexp.t)) = {
  let open QCheck.Gen;
  let rec go_typ = (t: Hazelnut.Htyp.t): QCheck.Gen.t(Hazelnut.Ztyp.t) =>
    switch (t) {
    | Hazelnut.Htyp.Arrow(t1, t2) =>
      frequency([
        (2, pure(Hazelnut.Ztyp.Cursor(t))),
        (1, map(zt1 => Hazelnut.Ztyp.LArrow(zt1, t2), go_typ(t1))),
        (1, map(zt2 => Hazelnut.Ztyp.RArrow(t1, zt2), go_typ(t2))),
      ])
    | _ => pure(Hazelnut.Ztyp.Cursor(t))
    };
  let rec go = (e: Hazelnut.Hexp.t): QCheck.Gen.t(Hazelnut.Zexp.t) =>
    switch (e) {
    | Hazelnut.Hexp.Lam(x, t, body) =>
      frequency([
        (2, pure(Hazelnut.Zexp.Cursor(e))),
        (1, map(zt => Hazelnut.Zexp.LLam(x, zt, body), go_typ(t))),
        (1, map(zb => Hazelnut.Zexp.RLam(x, t, zb), go(body))),
      ])
    | Hazelnut.Hexp.Ap(e1, e2) =>
      frequency([
        (2, pure(Hazelnut.Zexp.Cursor(e))),
        (1, map(ze1 => Hazelnut.Zexp.LAp(ze1, e2), go(e1))),
        (1, map(ze2 => Hazelnut.Zexp.RAp(e1, ze2), go(e2))),
      ])
    | Hazelnut.Hexp.Plus(e1, e2) =>
      frequency([
        (2, pure(Hazelnut.Zexp.Cursor(e))),
        (1, map(ze1 => Hazelnut.Zexp.LPlus(ze1, e2), go(e1))),
        (1, map(ze2 => Hazelnut.Zexp.RPlus(e1, ze2), go(e2))),
      ])
    | Hazelnut.Hexp.Asc(e1, t) =>
      frequency([
        (2, pure(Hazelnut.Zexp.Cursor(e))),
        (1, map(ze1 => Hazelnut.Zexp.LAsc(ze1, t), go(e1))),
        (1, map(zt => Hazelnut.Zexp.RAsc(e1, zt), go_typ(t))),
      ])
    | Hazelnut.Hexp.Mark(e1, m) =>
      frequency([
        (2, pure(Hazelnut.Zexp.Cursor(e))),
        (1, map(ze1 => Hazelnut.Zexp.Mark(ze1, m), go(e1))),
      ])
    | _ => pure(Hazelnut.Zexp.Cursor(e))
    };
  let* e = gen_hexp([]);
  let+ ze = go(e);
  (ze, e);
};

let show_htyp = Hazelnut.Htyp.show;
let show_hexp = Hazelnut.Hexp.show;
let show_zexp = Hazelnut.Zexp.show;

// Mark-erase — strip marks from an Hexp (Zhao et al. 2024, Fig. 3).
let rec mark_erase = (e: Hazelnut.Hexp.t): Hazelnut.Hexp.t =>
  switch (e) {
  | Mark(e1, _) => mark_erase(e1)
  | Var(_) as e
  | NumLit(_) as e
  | EHole as e => e
  | Plus(e1, e2) => Plus(mark_erase(e1), mark_erase(e2))
  | Lam(x, t, body) => Lam(x, t, mark_erase(body))
  | Ap(e1, e2) => Ap(mark_erase(e1), mark_erase(e2))
  | Asc(e1, t) => Asc(mark_erase(e1), t)
  };

// =====================================================================
// Property: type_consistent is reflexive — τ ∼ τ
// =====================================================================
let prop_consistent_reflexive =
  QCheck.Test.make(
    ~name="type_consistent is reflexive",
    ~count=200,
    QCheck.make(gen_htyp, ~print=show_htyp),
    t =>
    try(Hazelnut.type_consistent(t, t)) {
    | Hazelnut.Unimplemented => true
    },
  );

// =====================================================================
// Property: type_consistent is symmetric — τ₁ ∼ τ₂ ⟺ τ₂ ∼ τ₁
// =====================================================================
let prop_consistent_symmetric =
  QCheck.Test.make(
    ~name="type_consistent is symmetric",
    ~count=200,
    QCheck.make(
      QCheck.Gen.pair(gen_htyp, gen_htyp),
      ~print=((t1, t2)) =>
        "(" ++ show_htyp(t1) ++ ", " ++ show_htyp(t2) ++ ")",
    ),
    ((t1, t2)) =>
    try(
      Hazelnut.type_consistent(t1, t2) == Hazelnut.type_consistent(t2, t1)
    ) {
    | Hazelnut.Unimplemented => true
    },
  );

// =====================================================================
// Property: matched_arrow_typ(Arrow(t1, t2)) = Some((t1, t2))
// =====================================================================
let prop_matched_arrow_roundtrip =
  QCheck.Test.make(
    ~name="matched_arrow_typ(Arrow(t1, t2)) = Some((t1, t2))",
    ~count=200,
    QCheck.make(
      QCheck.Gen.pair(gen_htyp, gen_htyp),
      ~print=((t1, t2)) =>
        "(" ++ show_htyp(t1) ++ ", " ++ show_htyp(t2) ++ ")",
    ),
    ((t1, t2)) =>
    try(
      switch (Hazelnut.matched_arrow_typ(Arrow(t1, t2))) {
      | Some((t1', t2')) =>
        Hazelnut.Htyp.compare(t1, t1') == 0
        && Hazelnut.Htyp.compare(t2, t2') == 0
      | None => false
      }
    ) {
    | Hazelnut.Unimplemented => true
    },
  );

// =====================================================================
// Property: erase_typ round-trips through Cursor — erase(Cursor(t)) = t
// =====================================================================
let prop_erase_typ_cursor_id =
  QCheck.Test.make(
    ~name="erase_typ(Cursor(t)) = t",
    ~count=200,
    QCheck.make(gen_htyp, ~print=show_htyp),
    t =>
    try(Hazelnut.Htyp.compare(Hazelnut.erase_typ(Cursor(t)), t) == 0) {
    | Hazelnut.Unimplemented => true
    },
  );

// =====================================================================
// Property: erase_exp(Cursor(e)) = e
// =====================================================================
let prop_erase_exp_cursor_id =
  QCheck.Test.make(
    ~name="erase_exp(Cursor(e)) = e",
    ~count=200,
    QCheck.make(gen_hexp([]), ~print=show_hexp),
    e =>
    try(Hazelnut.Hexp.compare(Hazelnut.erase_exp(Cursor(e)), e) == 0) {
    | Hazelnut.Unimplemented => true
    },
  );

// =====================================================================
// Property: erase_exp recovers the expression from any zipper built
// from it.
// =====================================================================
let prop_erase_exp_roundtrip =
  QCheck.Test.make(
    ~name="erase_exp(ze) = e when ze is built from e",
    ~count=200,
    QCheck.make(
      gen_zexp_from_hexp,
      ~print=((ze, e)) =>
        "ze=" ++ show_zexp(ze) ++ " e=" ++ show_hexp(e),
    ),
    ((ze, e)) =>
    try(Hazelnut.Hexp.compare(Hazelnut.erase_exp(ze), e) == 0) {
    | Hazelnut.Unimplemented => true
    },
  );

// =====================================================================
// Property (Theorem 2.2): marking preserves the underlying expression
// modulo marks, i.e. mark_erase(ě) = e.
// =====================================================================
let prop_marking_well_formedness =
  QCheck.Test.make(
    ~name="mark_erase(mark_syn(e)) = e",
    ~count=500,
    QCheck.make(gen_hexp([]), ~print=show_hexp),
    e =>
    try({
      let (em, _t) = Hazelnut.mark_syn(TypCtx.empty, e);
      Hazelnut.Hexp.compare(mark_erase(em), e) == 0;
    }) {
    | Hazelnut.Unimplemented => true
    },
  );

// =====================================================================
// Property (Theorem 2.4): marking is deterministic.
// =====================================================================
let prop_marking_unicity =
  QCheck.Test.make(
    ~name="mark_syn deterministic",
    ~count=300,
    QCheck.make(gen_hexp([]), ~print=show_hexp),
    e =>
    try({
      let (em1, t1) = Hazelnut.mark_syn(TypCtx.empty, e);
      let (em2, t2) = Hazelnut.mark_syn(TypCtx.empty, e);
      Hazelnut.Hexp.compare(em1, em2) == 0
      && Hazelnut.Htyp.compare(t1, t2) == 0;
    }) {
    | Hazelnut.Unimplemented => true
    },
  );

// =====================================================================
// Property (Movement Erasure Invariance): Move actions preserve the
// cursor erasure.
// =====================================================================
let gen_dir: QCheck.Gen.t(Hazelnut.Dir.t) = {
  let open QCheck.Gen;
  oneof([
    pure(Hazelnut.Dir.Child(One)),
    pure(Hazelnut.Dir.Child(Two)),
    pure(Hazelnut.Dir.Parent),
  ]);
};

let prop_movement_erasure_invariance =
  QCheck.Test.make(
    ~name="Movement erasure invariance",
    ~count=500,
    QCheck.make(
      QCheck.Gen.pair(gen_zexp_from_hexp, gen_dir),
      ~print=(((ze, _e), _d)) => "ze=" ++ show_zexp(ze),
    ),
    (((ze, _e), d)) =>
    try({
      let erased = Hazelnut.erase_exp(ze);
      let ze' = Hazelnut.syn_action(ze, Move(d));
      let erased' = Hazelnut.erase_exp(ze');
      Hazelnut.Hexp.compare(erased, erased') == 0;
    }) {
    | Hazelnut.Unimplemented => true
    },
  );

// =====================================================================
// Property: syn_action never changes the erasure of a non-Move action
// in a way that escapes re-marking, i.e. the post-action unmarked
// expression is still well-formed and can be re-marked.  The simplest
// check is that mark_syn doesn't raise on erase(syn_action(ze, a)).
// =====================================================================
let gen_action: QCheck.Gen.t(Hazelnut.Action.t) = {
  let open QCheck.Gen;
  frequency([
    (2, pure(Hazelnut.Action.Move(Child(One)))),
    (2, pure(Hazelnut.Action.Move(Child(Two)))),
    (2, pure(Hazelnut.Action.Move(Parent))),
    (3, pure(Hazelnut.Action.Del)),
    (1, pure(Hazelnut.Action.Construct(Arrow))),
    (1, pure(Hazelnut.Action.Construct(Num))),
    (2, pure(Hazelnut.Action.Construct(Asc))),
    (1, map(x => Hazelnut.Action.Construct(Var(x)), gen_varname)),
    (1, map(x => Hazelnut.Action.Construct(Lam(x)), gen_varname)),
    (2, pure(Hazelnut.Action.Construct(Ap))),
    (
      1,
      map(n => Hazelnut.Action.Construct(NumLit(n)), QCheck.Gen.small_nat),
    ),
    (2, pure(Hazelnut.Action.Construct(Plus))),
  ]);
};

let prop_action_preserves_markability =
  QCheck.Test.make(
    ~name="syn_action produces markable expressions",
    ~count=500,
    QCheck.make(
      QCheck.Gen.pair(gen_zexp_from_hexp, gen_action),
      ~print=(((ze, _e), _a)) => "ze=" ++ show_zexp(ze),
    ),
    (((ze, _e), a)) =>
    try({
      let ze' = Hazelnut.syn_action(ze, a);
      let erased = Hazelnut.erase_exp(ze');
      let _ = Hazelnut.mark_syn(TypCtx.empty, erased);
      true;
    }) {
    | Hazelnut.Unimplemented => true
    },
  );

let qcheck_tests =
  List.map(
    QCheck_alcotest.to_alcotest,
    [
      prop_consistent_reflexive,
      prop_consistent_symmetric,
      prop_matched_arrow_roundtrip,
      prop_erase_typ_cursor_id,
      prop_erase_exp_cursor_id,
      prop_erase_exp_roundtrip,
      prop_marking_well_formedness,
      prop_marking_unicity,
      prop_movement_erasure_invariance,
      prop_action_preserves_markability,
    ],
  );
