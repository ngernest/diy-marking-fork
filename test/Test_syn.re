open Alcotest;
open Test_interface;
module Hazelnut = Hazelnut_lib.Hazelnut;

module TypCtx = Map.Make(String);
type typctx = Hazelnut.TypCtx.t(Hazelnut.Htyp.t);

// =====================================================================
// mark_syn tests (Zhao et al. 2024, §2.1).
//
// mark_syn is a TOTAL function from (Γ, e) to (ě, τ) — marking never
// fails. Each test checks both the synthesized type and, where relevant,
// the marked expression that is produced.
//
// Rule coverage:
//   MKSNum   (§2.1.1)  — number literals synthesize Num
//   MKSPlus  (§2.1.1)  — addition synthesizes Num
//   MKSVar   (§2.1.3)  — bound variable synthesizes its context type
//   MKSFree  (§2.1.3)  — free variable is marked L x M_Free, synth Hole
//   MKSLam   (§2.1.4)  — λx:τ₁.e synthesizes τ₁→τ₂
//   MKSAp1   (§2.1.5)  — e₁ e₂ when e₁ ⇒ arrow
//   MKSAp2   (§2.1.5)  — e₁ e₂ when e₁ ⇒ non-arrow → mark with NonArrowAp
//   MKSHole  (§2.1.8)  — empty hole synthesizes Hole
// plus MKSAsc for ascriptions (an extension of the base calculus).
//
// The checks deliberately include subterms that are compound (Plus of
// Plusses, Ap of Aps, etc.), because a common mistake is to only
// recurse through value-like forms.
// =====================================================================

let typ = (ctx, e) => snd(Hazelnut.mark_syn(ctx, e));

let marked = (ctx, e) => fst(Hazelnut.mark_syn(ctx, e));

// ---------- MKSNum / NumLit ----------

let test_mksnum_1 = () => {
  let ctx: typctx = TypCtx.empty;
  check(htyp_typ, "n ⇒ Num", typ(ctx, NumLit(1)), Num);
};

let test_mksnum_2 = () => {
  let ctx: typctx = TypCtx.empty;
  check(htyp_typ, "negative n ⇒ Num", typ(ctx, NumLit(-1)), Num);
};

let test_mksnum_unmarked = () => {
  let ctx: typctx = TypCtx.empty;
  // Well-typed expression should be markless (Theorem 2.3).
  check(hexp_typ, "marked = NumLit(5)", marked(ctx, NumLit(5)), NumLit(5));
};

// ---------- MKSPlus ----------

let test_mksplus_1 = () => {
  let ctx: typctx = TypCtx.empty;
  check(
    htyp_typ,
    "1+2 ⇒ Num",
    typ(ctx, Plus(NumLit(1), NumLit(2))),
    Num,
  );
};

let test_mksplus_2 = () => {
  let ctx: typctx = TypCtx.singleton("x", Hazelnut.Htyp.Num);
  check(
    htyp_typ,
    "1 + x ⇒ Num",
    typ(ctx, Plus(NumLit(1), Var("x"))),
    Num,
  );
};

// Plus of Plusses — catches recursion bugs where only leaves are handled.
let test_mksplus_3_both_compound = () => {
  let ctx: typctx = TypCtx.empty;
  let he: Hazelnut.Hexp.t =
    Plus(Plus(NumLit(2), NumLit(3)), Plus(NumLit(4), NumLit(5)));
  check(htyp_typ, "compound Plus ⇒ Num", typ(ctx, he), Num);
};

// Plus against a Lam operand — Lam doesn't analyse at Num, so a mark
// appears somewhere in the result (Theorem 2.3).
let test_mksplus_4_bad_operand_marked = () => {
  let ctx: typctx = TypCtx.empty;
  let he: Hazelnut.Hexp.t = Plus(Lam("x", Num, Var("x")), NumLit(1));
  let (e', t') = Hazelnut.mark_syn(ctx, he);
  // The overall expression still synthesizes Num.
  check(htyp_typ, "bad Plus still ⇒ Num", t', Num);
  // ...but the marked expression should not be the same as the input
  // (a mark was inserted somewhere).
  check(
    bool,
    "mark inserted on bad operand",
    Hazelnut.Hexp.compare(e', he) == 0,
    false,
  );
};

// ---------- MKSVar ----------

let test_mksvar_bound = () => {
  let ctx: typctx = TypCtx.singleton("x", Hazelnut.Htyp.Num);
  check(htyp_typ, "x ⇒ Num", typ(ctx, Var("x")), Num);
  check(hexp_typ, "bound x is markless", marked(ctx, Var("x")), Var("x"));
};

let test_mksvar_arrow = () => {
  let ctx: typctx =
    TypCtx.singleton("f", Hazelnut.Htyp.Arrow(Num, Arrow(Num, Num)));
  check(
    htyp_typ,
    "f ⇒ Num→(Num→Num)",
    typ(ctx, Var("f")),
    Arrow(Num, Arrow(Num, Num)),
  );
};

// Lookup picks the right name when several are in scope.
let test_mksvar_multi_scope = () => {
  let ctx: typctx =
    TypCtx.empty
    |> TypCtx.add("x", Hazelnut.Htyp.Num)
    |> TypCtx.add("f", Hazelnut.Htyp.Arrow(Num, Num))
    |> TypCtx.add("y", Hazelnut.Htyp.Hole);
  check(
    htyp_typ,
    "f picks Arrow(Num, Num)",
    typ(ctx, Var("f")),
    Arrow(Num, Num),
  );
};

// ---------- MKSFree ----------

let test_mksfree_1 = () => {
  let ctx: typctx = TypCtx.empty;
  check(htyp_typ, "free x ⇒ Hole", typ(ctx, Var("x")), Hole);
  check(
    hexp_typ,
    "free x is marked L x M_Free",
    marked(ctx, Var("x")),
    Mark(Var("x"), Free),
  );
};

// ---------- MKSHole ----------

let test_mkshole_1 = () => {
  let ctx: typctx = TypCtx.empty;
  check(htyp_typ, "LM ⇒ Hole", typ(ctx, EHole), Hole);
  check(hexp_typ, "LM markless", marked(ctx, EHole), EHole);
};

// Variable whose declared type is Hole also synthesizes Hole.
let test_mkshole_2 = () => {
  let ctx: typctx = TypCtx.singleton("x", Hazelnut.Htyp.Hole);
  check(htyp_typ, "x:? ⇒ Hole", typ(ctx, Var("x")), Hole);
};

// ---------- MKSAsc ----------

let test_mksasc_1 = () => {
  let ctx: typctx = TypCtx.empty;
  let he: Hazelnut.Hexp.t =
    Asc(Lam("x", Num, Plus(NumLit(1), NumLit(2))), Arrow(Num, Num));
  check(htyp_typ, "(λx:Num.1+2 : Num→Num) ⇒ Num→Num", typ(ctx, he), Arrow(Num, Num));
};

let test_mksasc_2 = () => {
  let ctx: typctx = TypCtx.singleton("x", Hazelnut.Htyp.Num);
  let he: Hazelnut.Hexp.t = Asc(Var("x"), Hole);
  check(htyp_typ, "(x : Hole) ⇒ Hole", typ(ctx, he), Hole);
};

// Nested Asc.
let test_mksasc_3 = () => {
  let ctx: typctx = TypCtx.empty;
  let he: Hazelnut.Hexp.t =
    Asc(Asc(Plus(NumLit(1), NumLit(2)), Num), Num);
  check(htyp_typ, "nested Asc ⇒ Num", typ(ctx, he), Num);
};

// Asc of a higher-order lambda.
let test_mksasc_4 = () => {
  let ctx: typctx = TypCtx.empty;
  let he: Hazelnut.Hexp.t =
    Asc(
      Lam(
        "f",
        Arrow(Num, Num),
        Lam("x", Num, Ap(Var("f"), Var("x"))),
      ),
      Arrow(Arrow(Num, Num), Arrow(Num, Num)),
    );
  check(
    htyp_typ,
    "curried Asc ⇒ arrow",
    typ(ctx, he),
    Arrow(Arrow(Num, Num), Arrow(Num, Num)),
  );
};

// ---------- MKSLam ----------

let test_mkslam_1 = () => {
  let ctx: typctx = TypCtx.empty;
  let he: Hazelnut.Hexp.t = Lam("x", Num, Plus(Var("x"), NumLit(1)));
  check(htyp_typ, "λx:Num.x+1 ⇒ Num→Num", typ(ctx, he), Arrow(Num, Num));
};

// Nested Lam.
let test_mkslam_2_nested = () => {
  let ctx: typctx = TypCtx.empty;
  let he: Hazelnut.Hexp.t =
    Lam(
      "f",
      Arrow(Num, Num),
      Lam("x", Num, Ap(Var("f"), Plus(Var("x"), NumLit(1)))),
    );
  check(
    htyp_typ,
    "curried Lam ⇒ arrow",
    typ(ctx, he),
    Arrow(Arrow(Num, Num), Arrow(Num, Num)),
  );
};

// ---------- MKSAp1 ----------

let test_mksap1 = () => {
  let ctx: typctx = TypCtx.singleton("f", Hazelnut.Htyp.Arrow(Num, Num));
  check(htyp_typ, "f(1) ⇒ Num", typ(ctx, Ap(Var("f"), NumLit(1))), Num);
};

// Higher-order — argument is a lambda.
let test_mksap1_ho = () => {
  let ctx: typctx =
    TypCtx.singleton("h", Hazelnut.Htyp.Arrow(Arrow(Num, Num), Num));
  let he: Hazelnut.Hexp.t =
    Ap(Var("h"), Lam("y", Num, NumLit(1)));
  check(htyp_typ, "h(λy:Num.1) ⇒ Num", typ(ctx, he), Num);
};

// Curried application.
let test_mksap1_curried = () => {
  let ctx: typctx =
    TypCtx.singleton("f", Hazelnut.Htyp.Arrow(Num, Arrow(Num, Num)));
  let he: Hazelnut.Hexp.t = Ap(Ap(Var("f"), NumLit(1)), NumLit(2));
  check(htyp_typ, "f(1)(2) ⇒ Num", typ(ctx, he), Num);
};

// ---------- MKSAp2 ----------

// Applying a Hole (applicable via MAHole):
let test_mksap_mahole = () => {
  let ctx: typctx = TypCtx.empty;
  check(
    htyp_typ,
    "LM(1) ⇒ Hole",
    typ(ctx, Ap(EHole, NumLit(1))),
    Hole,
  );
};

// Applying a Num — NonArrowAp mark should appear.
let test_mksap2_non_arrow = () => {
  let ctx: typctx = TypCtx.empty;
  let he: Hazelnut.Hexp.t = Ap(NumLit(5), NumLit(1));
  let (e', t') = Hazelnut.mark_syn(ctx, he);
  check(htyp_typ, "Num-applied ⇒ Hole", t', Hole);
  check(
    hexp_typ,
    "NonArrowAp mark placed",
    e',
    Ap(Mark(NumLit(5), NonArrowAp), NumLit(1)),
  );
};

// Free variable in applicand — the Free mark is applied first, and
// then the application proceeds via MAHole.
let test_mksap_free_applicand = () => {
  let ctx: typctx = TypCtx.empty;
  let he: Hazelnut.Hexp.t = Ap(Var("g"), NumLit(1));
  let (e', t') = Hazelnut.mark_syn(ctx, he);
  check(htyp_typ, "Free applicand ⇒ Hole", t', Hole);
  check(
    hexp_typ,
    "free applicand marked as Free",
    e',
    Ap(Mark(Var("g"), Free), NumLit(1)),
  );
};

// ---------- Mark re-entry ----------
// An incoming Mark is stripped and re-marked from scratch (so that
// marking is idempotent on already-marked expressions).

let test_mark_restart_free = () => {
  let ctx: typctx = TypCtx.empty;
  let he: Hazelnut.Hexp.t = Mark(Var("y"), Free);
  let (_, t) = Hazelnut.mark_syn(ctx, he);
  check(htyp_typ, "re-mark of L y M_Free ⇒ Hole", t, Hole);
};

let test_mark_restart_changes = () => {
  // Previously marked as NonArrowAp, but the underlying expression is
  // perfectly well-typed — re-marking should remove the spurious mark.
  let ctx: typctx = TypCtx.singleton("incr", Hazelnut.Htyp.Arrow(Num, Num));
  let he: Hazelnut.Hexp.t =
    Mark(Asc(Ap(Var("incr"), NumLit(1)), Num), NonArrowAp);
  let (_, t) = Hazelnut.mark_syn(ctx, he);
  check(
    htyp_typ,
    "underlying Asc synthesises Num after mark strip",
    t,
    Num,
  );
};

let syn_tests = [
  ("test_mksnum_1", `Quick, test_mksnum_1),
  ("test_mksnum_2", `Quick, test_mksnum_2),
  ("test_mksnum_unmarked", `Quick, test_mksnum_unmarked),
  ("test_mksplus_1", `Quick, test_mksplus_1),
  ("test_mksplus_2", `Quick, test_mksplus_2),
  ("test_mksplus_3_both_compound", `Quick, test_mksplus_3_both_compound),
  (
    "test_mksplus_4_bad_operand_marked",
    `Quick,
    test_mksplus_4_bad_operand_marked,
  ),
  ("test_mksvar_bound", `Quick, test_mksvar_bound),
  ("test_mksvar_arrow", `Quick, test_mksvar_arrow),
  ("test_mksvar_multi_scope", `Quick, test_mksvar_multi_scope),
  ("test_mksfree_1", `Quick, test_mksfree_1),
  ("test_mkshole_1", `Quick, test_mkshole_1),
  ("test_mkshole_2", `Quick, test_mkshole_2),
  ("test_mksasc_1", `Quick, test_mksasc_1),
  ("test_mksasc_2", `Quick, test_mksasc_2),
  ("test_mksasc_3", `Quick, test_mksasc_3),
  ("test_mksasc_4", `Quick, test_mksasc_4),
  ("test_mkslam_1", `Quick, test_mkslam_1),
  ("test_mkslam_2_nested", `Quick, test_mkslam_2_nested),
  ("test_mksap1", `Quick, test_mksap1),
  ("test_mksap1_ho", `Quick, test_mksap1_ho),
  ("test_mksap1_curried", `Quick, test_mksap1_curried),
  ("test_mksap_mahole", `Quick, test_mksap_mahole),
  ("test_mksap2_non_arrow", `Quick, test_mksap2_non_arrow),
  ("test_mksap_free_applicand", `Quick, test_mksap_free_applicand),
  ("test_mark_restart_free", `Quick, test_mark_restart_free),
  ("test_mark_restart_changes", `Quick, test_mark_restart_changes),
];
