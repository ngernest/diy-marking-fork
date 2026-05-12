open Alcotest;
open Test_interface;
module Hazelnut = Hazelnut_lib.Hazelnut;

module TypCtx = Map.Make(String);
type typctx = Hazelnut.TypCtx.t(Hazelnut.Htyp.t);

// =====================================================================
// Metatheorem-verification tests for the marked lambda calculus
// (Zhao et al. 2024, Theorems 2.1–2.4) and the edit-action calculus
// (Hazelnut 2017, Theorems 1–2).
//
//  * Theorem 2.1 (Marking Totality) — for every (Γ, e), mark_syn
//    returns *some* (ě, τ) without raising; similarly for mark_ana.
//    In this language this is enforced structurally (mark_syn /
//    mark_ana are non-optional functions), so we just exercise a
//    variety of shapes to make sure no case raises.
//
//  * Theorem 2.2 (Marking Well-Formedness) — erase(ě) = e for every
//    marking.  That is, marks are the *only* change the marker makes.
//
//  * Theorem 2.3 (Well-Typed / Ill-Typed) — well-typed expressions
//    leave no marks; ill-typed ones produce at least one.
//
//  * Theorem 2.4 (Marking Unicity) — marking is deterministic.
//
//  * Movement Erasure Invariance (Hazelnut 2017, Thm. 2, adapted for
//    the decoupled design) — Move actions preserve the cursor erasure.
// =====================================================================

// Helper: compute cursor erasure of the marked expression for Thm 2.2
// by stripping marks rather than cursors.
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

// Helper: does ě contain any Mark?
let rec is_markless = (e: Hazelnut.Hexp.t): bool =>
  switch (e) {
  | Mark(_, _) => false
  | Var(_)
  | NumLit(_)
  | EHole => true
  | Plus(e1, e2)
  | Ap(e1, e2) => is_markless(e1) && is_markless(e2)
  | Lam(_, _, body) => is_markless(body)
  | Asc(e1, _) => is_markless(e1)
  };

// ==================================================================
// Theorem 2.1 (Totality) — exercised by simply calling mark_syn /
// mark_ana on various expressions and checking they don't raise.
// ==================================================================

let assert_totality =
    (label: string, ctx: typctx, e: Hazelnut.Hexp.t) => {
  let _ = Hazelnut.mark_syn(ctx, e);
  check(pass, label ++ " totally marks", (), ());
};

let assert_totality_ana =
    (label: string, ctx: typctx, t: Hazelnut.Htyp.t, e: Hazelnut.Hexp.t) => {
  let _ = Hazelnut.mark_ana(ctx, t, e);
  check(pass, label ++ " totally marks (ana)", (), ());
};

let test_totality_free = () =>
  assert_totality("free var", TypCtx.empty, Var("nonesuch"));

let test_totality_weird_ap = () =>
  assert_totality(
    "applying a Num",
    TypCtx.empty,
    Ap(NumLit(1), NumLit(2)),
  );

let test_totality_nested_free = () =>
  assert_totality(
    "deep free var",
    TypCtx.empty,
    Lam("x", Num, Plus(Var("x"), Var("y"))),
  );

let test_totality_bad_plus = () =>
  assert_totality_ana(
    "Plus against arrow",
    TypCtx.empty,
    Arrow(Num, Num),
    Plus(NumLit(1), NumLit(2)),
  );

let test_totality_bad_lam_annot = () =>
  assert_totality_ana(
    "Lam with incon annotation",
    TypCtx.empty,
    Arrow(Num, Num),
    Lam("x", Arrow(Num, Num), NumLit(1)),
  );

// ==================================================================
// Theorem 2.2 (Well-Formedness) — mark_erase(ě) = e.
// ==================================================================

let check_well_formed_syn =
    (label: string, ctx: typctx, e: Hazelnut.Hexp.t) => {
  let (e', _) = Hazelnut.mark_syn(ctx, e);
  check(
    hexp_typ,
    label ++ ": mark_erase(ě) = e",
    mark_erase(e'),
    e,
  );
};

let check_well_formed_ana =
    (
      label: string,
      ctx: typctx,
      t: Hazelnut.Htyp.t,
      e: Hazelnut.Hexp.t,
    ) => {
  let e' = Hazelnut.mark_ana(ctx, t, e);
  check(
    hexp_typ,
    label ++ ": mark_erase(ě) = e (ana)",
    mark_erase(e'),
    e,
  );
};

let test_wf_free = () =>
  check_well_formed_syn("free var", TypCtx.empty, Var("x"));

let test_wf_nonarrow_ap = () =>
  check_well_formed_syn(
    "num applied",
    TypCtx.empty,
    Ap(NumLit(1), NumLit(2)),
  );

let test_wf_deeply_ill = () =>
  check_well_formed_syn(
    "deep ill-typed",
    TypCtx.empty,
    Plus(
      Lam("x", Num, Ap(Var("x"), Var("z"))),
      Ap(NumLit(4), NumLit(5)),
    ),
  );

let test_wf_ana_incon = () =>
  check_well_formed_ana(
    "NumLit at Arrow",
    TypCtx.empty,
    Arrow(Num, Num),
    NumLit(1),
  );

let test_wf_ana_lam_incon = () =>
  check_well_formed_ana(
    "Lam with incon annot",
    TypCtx.empty,
    Arrow(Num, Num),
    Lam("x", Arrow(Num, Num), NumLit(1)),
  );

// ==================================================================
// Theorem 2.3 — well-typed expressions leave no marks, ill-typed ones
// produce at least one.
// ==================================================================

let test_markless_numlit = () => {
  let (e', _) = Hazelnut.mark_syn(TypCtx.empty, NumLit(42));
  check(bool, "numlit markless", is_markless(e'), true);
};

let test_markless_well_typed_lam = () => {
  let he: Hazelnut.Hexp.t = Lam("x", Num, Plus(Var("x"), NumLit(1)));
  let (e', _) = Hazelnut.mark_syn(TypCtx.empty, he);
  check(bool, "well-typed lam markless", is_markless(e'), true);
};

let test_markless_well_typed_ap = () => {
  let ctx: typctx = TypCtx.singleton("f", Hazelnut.Htyp.Arrow(Num, Num));
  let he: Hazelnut.Hexp.t = Ap(Var("f"), Plus(NumLit(1), NumLit(2)));
  let (e', _) = Hazelnut.mark_syn(ctx, he);
  check(bool, "well-typed ap markless", is_markless(e'), true);
};

let test_marked_free_var = () => {
  let (e', _) = Hazelnut.mark_syn(TypCtx.empty, Var("y"));
  check(bool, "free var marked", is_markless(e'), false);
};

let test_marked_nonarrow_ap = () => {
  let (e', _) =
    Hazelnut.mark_syn(TypCtx.empty, Ap(NumLit(1), NumLit(2)));
  check(bool, "nonarrow ap marked", is_markless(e'), false);
};

// ==================================================================
// Theorem 2.4 (Unicity) — marking is deterministic.
// ==================================================================

let assert_deterministic_syn = (label: string, e: Hazelnut.Hexp.t) => {
  let (a, ta) = Hazelnut.mark_syn(TypCtx.empty, e);
  let (b, tb) = Hazelnut.mark_syn(TypCtx.empty, e);
  check(
    hexp_typ,
    label ++ ": marked expr deterministic",
    a,
    b,
  );
  check(
    htyp_typ,
    label ++ ": synth type deterministic",
    ta,
    tb,
  );
};

let test_unicity_plus = () =>
  assert_deterministic_syn("plus", Plus(NumLit(1), NumLit(2)));

let test_unicity_bad_ap = () =>
  assert_deterministic_syn("bad ap", Ap(NumLit(1), NumLit(2)));

let test_unicity_deep = () =>
  assert_deterministic_syn(
    "deep expr",
    Lam(
      "f",
      Arrow(Num, Num),
      Ap(Var("f"), Plus(Var("f"), NumLit(1))),
    ),
  );

// ==================================================================
// Movement Erasure Invariance — Move actions don't change the erasure.
// ==================================================================

let check_move_preserves =
    (label: string, ze: Hazelnut.Zexp.t, d: Hazelnut.Dir.t) => {
  let erased_before = Hazelnut.erase_exp(ze);
  let ze' = Hazelnut.syn_action(ze, Move(d));
  let erased_after = Hazelnut.erase_exp(ze');
  check(
    hexp_typ,
    label ++ ": move preserves erasure",
    erased_before,
    erased_after,
  );
};

let test_mei_plus_child1 = () =>
  check_move_preserves(
    "plus child1",
    Cursor(Plus(Plus(NumLit(1), NumLit(2)), Plus(NumLit(3), NumLit(4)))),
    Child(One),
  );

let test_mei_plus_child2 = () =>
  check_move_preserves(
    "plus child2",
    Cursor(Plus(Plus(NumLit(1), NumLit(2)), Plus(NumLit(3), NumLit(4)))),
    Child(Two),
  );

let test_mei_lam_body = () =>
  check_move_preserves(
    "lam body",
    Cursor(Lam("x", Num, Plus(Var("x"), NumLit(1)))),
    Child(Two),
  );

let test_mei_lam_annot = () =>
  check_move_preserves(
    "lam annot",
    Cursor(Lam("x", Num, Plus(Var("x"), NumLit(1)))),
    Child(One),
  );

let test_mei_asc_child2_then_parent = () => {
  let ze: Hazelnut.Zexp.t = Cursor(Asc(NumLit(1), Arrow(Num, Num)));
  check_move_preserves("asc child2", ze, Child(Two));
  let ze_in = Hazelnut.syn_action(ze, Move(Child(Two)));
  check_move_preserves("asc child2 then parent", ze_in, Parent);
};

// Round trip: Child1 then Parent gets back to the same cursor.
let test_mei_round_trip = () => {
  let ze: Hazelnut.Zexp.t =
    Cursor(Asc(Lam("x", Num, Plus(Var("x"), NumLit(2))), Arrow(Num, Num)));
  let ze1 = Hazelnut.syn_action(ze, Move(Child(One)));
  let ze2 = Hazelnut.syn_action(ze1, Move(Parent));
  check(zexp_typ, "round-trip returns to start", ze2, ze);
};

// ==================================================================
// fold_zexp_mexp preserves cursor erasure but can move marks onto the
// zipper.  Here we check the erasure-equality property.
// ==================================================================

let check_fold_preserves_erasure =
    (label: string, z: Hazelnut.Zexp.t) => {
  let e = Hazelnut.erase_exp(z);
  let (em, _t) = Hazelnut.mark_syn(TypCtx.empty, e);
  let z' = Hazelnut.fold_zexp_mexp(z, em);
  // Erasing the folded zipper then stripping marks should equal the
  // original (unmarked) erasure of z.
  check(
    hexp_typ,
    label ++ ": fold preserves erasure modulo marks",
    mark_erase(Hazelnut.erase_exp(z')),
    e,
  );
};

let test_fold_well_typed = () =>
  check_fold_preserves_erasure(
    "well-typed",
    RLam("x", Num, Cursor(Plus(Var("x"), NumLit(1)))),
  );

let test_fold_free_inside = () =>
  check_fold_preserves_erasure(
    "free var inside zipper",
    LPlus(Cursor(Var("z")), NumLit(1)),
  );

let test_fold_bad_ap = () =>
  check_fold_preserves_erasure(
    "non-arrow ap in zipper",
    LAp(Cursor(NumLit(1)), NumLit(2)),
  );

let properties_tests = [
  // Totality
  ("totality_free", `Quick, test_totality_free),
  ("totality_weird_ap", `Quick, test_totality_weird_ap),
  ("totality_nested_free", `Quick, test_totality_nested_free),
  ("totality_bad_plus", `Quick, test_totality_bad_plus),
  ("totality_bad_lam_annot", `Quick, test_totality_bad_lam_annot),
  // Well-formedness
  ("wf_free", `Quick, test_wf_free),
  ("wf_nonarrow_ap", `Quick, test_wf_nonarrow_ap),
  ("wf_deeply_ill", `Quick, test_wf_deeply_ill),
  ("wf_ana_incon", `Quick, test_wf_ana_incon),
  ("wf_ana_lam_incon", `Quick, test_wf_ana_lam_incon),
  // Markless / Marked
  ("markless_numlit", `Quick, test_markless_numlit),
  ("markless_well_typed_lam", `Quick, test_markless_well_typed_lam),
  ("markless_well_typed_ap", `Quick, test_markless_well_typed_ap),
  ("marked_free_var", `Quick, test_marked_free_var),
  ("marked_nonarrow_ap", `Quick, test_marked_nonarrow_ap),
  // Unicity
  ("unicity_plus", `Quick, test_unicity_plus),
  ("unicity_bad_ap", `Quick, test_unicity_bad_ap),
  ("unicity_deep", `Quick, test_unicity_deep),
  // Movement erasure invariance
  ("mei_plus_child1", `Quick, test_mei_plus_child1),
  ("mei_plus_child2", `Quick, test_mei_plus_child2),
  ("mei_lam_body", `Quick, test_mei_lam_body),
  ("mei_lam_annot", `Quick, test_mei_lam_annot),
  ("mei_asc_child2_then_parent", `Quick, test_mei_asc_child2_then_parent),
  ("mei_round_trip", `Quick, test_mei_round_trip),
  // fold_zexp_mexp erasure
  ("fold_well_typed", `Quick, test_fold_well_typed),
  ("fold_free_inside", `Quick, test_fold_free_inside),
  ("fold_bad_ap", `Quick, test_fold_bad_ap),
];
