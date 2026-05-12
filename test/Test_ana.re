open Alcotest;
open Test_interface;
module Hazelnut = Hazelnut_lib.Hazelnut;

module TypCtx = Map.Make(String);
type typctx = Hazelnut.TypCtx.t(Hazelnut.Htyp.t);

// =====================================================================
// mark_ana tests (Zhao et al. 2024, §2.1).
//
// mark_ana is TOTAL: for every (Γ, τ, e) there exists ě such that
// Γ ⊢ e ↬ ě ⇐ τ (Theorem 2.1). Tests focus on:
//
//   MKASubsume           — consistent with synthesised type, no mark
//   MKAInconsistentTypes — inconsistent with synth, mark L ě M_Inconsistent
//   MKALam1              — λ against matched arrow, annotations agree
//   MKALam3              — λ against matched arrow, annotations disagree
//                          → mark L λx:τ.ě M_LamAscIncon
//   (MKALam2 from the paper would apply if Lam had no annotation; since
//    our Lam is annotated, the non-matched-arrow case is handled by
//    subsumption.)
//
// As with the synthesis tests, compound sub-expressions are used
// deliberately to exercise recursion.
// =====================================================================

// --------------- MKASubsume ---------------

let test_subsume_num = () => {
  let ctx: typctx = TypCtx.empty;
  let he: Hazelnut.Hexp.t = NumLit(1);
  let e': Hazelnut.Hexp.t = Hazelnut.mark_ana(ctx, Num, he);
  check(hexp_typ, "NumLit at Num is markless", e', he);
};

let test_subsume_num_against_hole = () => {
  let ctx: typctx = TypCtx.empty;
  let he: Hazelnut.Hexp.t = NumLit(1);
  let e': Hazelnut.Hexp.t = Hazelnut.mark_ana(ctx, Hole, he);
  check(hexp_typ, "NumLit against Hole is markless", e', he);
};

let test_subsume_hole_typed_var = () => {
  let ctx: typctx = TypCtx.singleton("h", Hazelnut.Htyp.Hole);
  let he: Hazelnut.Hexp.t = Var("h");
  let e': Hazelnut.Hexp.t = Hazelnut.mark_ana(ctx, Arrow(Num, Num), he);
  check(
    hexp_typ,
    "hole-typed var is consistent with anything",
    e',
    he,
  );
};

let test_subsume_compound_plus = () => {
  let ctx: typctx = TypCtx.empty;
  let he: Hazelnut.Hexp.t =
    Plus(Plus(NumLit(2), NumLit(3)), Plus(NumLit(4), NumLit(5)));
  let e': Hazelnut.Hexp.t = Hazelnut.mark_ana(ctx, Num, he);
  check(hexp_typ, "compound Plus at Num is markless", e', he);
};

// --------------- MKAInconsistentTypes ---------------

let test_incon_num_at_arrow = () => {
  let ctx: typctx = TypCtx.empty;
  let he: Hazelnut.Hexp.t = NumLit(1);
  let e': Hazelnut.Hexp.t = Hazelnut.mark_ana(ctx, Arrow(Num, Num), he);
  check(
    hexp_typ,
    "NumLit against arrow gets Inconsistent mark",
    e',
    Mark(NumLit(1), Inconsistent),
  );
};

let test_incon_plus_at_arrow = () => {
  let ctx: typctx = TypCtx.empty;
  let he: Hazelnut.Hexp.t = Plus(NumLit(1), NumLit(2));
  let e': Hazelnut.Hexp.t = Hazelnut.mark_ana(ctx, Arrow(Num, Num), he);
  check(
    hexp_typ,
    "Plus against arrow gets Inconsistent mark",
    e',
    Mark(Plus(NumLit(1), NumLit(2)), Inconsistent),
  );
};

// --------------- MKALam1: matched arrow, consistent annotation ---------------

let test_mkalam1_simple = () => {
  let ctx: typctx = TypCtx.empty;
  let he: Hazelnut.Hexp.t = Lam("x", Num, Plus(Var("x"), NumLit(1)));
  let e': Hazelnut.Hexp.t = Hazelnut.mark_ana(ctx, Arrow(Num, Num), he);
  check(hexp_typ, "well-annotated Lam is markless", e', he);
};

// Matched-arrow into Hole: λx:Num.e ⇐ Hole (since Hole ▸→ Hole→Hole).
let test_mkalam1_at_hole = () => {
  let ctx: typctx = TypCtx.empty;
  let he: Hazelnut.Hexp.t = Lam("x", Num, Plus(Var("x"), NumLit(1)));
  let e': Hazelnut.Hexp.t = Hazelnut.mark_ana(ctx, Hole, he);
  check(hexp_typ, "Lam against Hole is markless", e', he);
};

let test_mkalam1_nested = () => {
  let ctx: typctx = TypCtx.empty;
  let he: Hazelnut.Hexp.t =
    Lam(
      "f",
      Arrow(Num, Num),
      Lam("x", Num, Ap(Var("f"), Plus(Var("x"), NumLit(1)))),
    );
  let e': Hazelnut.Hexp.t =
    Hazelnut.mark_ana(
      ctx,
      Arrow(Arrow(Num, Num), Arrow(Num, Num)),
      he,
    );
  check(hexp_typ, "curried Lam well-typed is markless", e', he);
};

// --------------- MKALam3: matched arrow, inconsistent annotation ---------------

let test_mkalam3_incon_annotation = () => {
  let ctx: typctx = TypCtx.empty;
  let he: Hazelnut.Hexp.t = Lam("x", Arrow(Num, Num), NumLit(1));
  let e': Hazelnut.Hexp.t = Hazelnut.mark_ana(ctx, Arrow(Num, Num), he);
  // λx:(Num→Num).1 ⇐ Num→Num — annotation (Num→Num) ≁ Num.
  check(
    hexp_typ,
    "bad Lam annotation is marked LamAscIncon",
    e',
    Mark(Lam("x", Arrow(Num, Num), NumLit(1)), LamAscIncon),
  );
};

// Annotation is Num but expected arg is Arrow — inconsistent.
let test_mkalam3_num_vs_arrow_annotation = () => {
  let ctx: typctx = TypCtx.empty;
  let he: Hazelnut.Hexp.t = Lam("x", Num, NumLit(1));
  let e': Hazelnut.Hexp.t =
    Hazelnut.mark_ana(ctx, Arrow(Arrow(Num, Num), Num), he);
  check(
    hexp_typ,
    "arrow-expected, num-annotated Lam marked LamAscIncon",
    e',
    Mark(Lam("x", Num, NumLit(1)), LamAscIncon),
  );
};

// --------------- Falling back through subsumption ---------------

// Lam analysed at Num falls back to subsume — Lam synthesises arrow,
// which is inconsistent with Num, so mark as Inconsistent on the
// outside.
let test_lam_at_num_inconsistent = () => {
  let ctx: typctx = TypCtx.empty;
  let he: Hazelnut.Hexp.t = Lam("x", Num, NumLit(1));
  let e': Hazelnut.Hexp.t = Hazelnut.mark_ana(ctx, Num, he);
  check(
    hexp_typ,
    "Lam against Num marked Inconsistent",
    e',
    Mark(Lam("x", Num, NumLit(1)), Inconsistent),
  );
};

// --------------- Recursive analysis inside Plus ---------------

// Plus analysed at Num: each operand analysed at Num; bad operands
// should get the Inconsistent mark.
let test_ana_plus_bad_operand = () => {
  let ctx: typctx = TypCtx.empty;
  let he: Hazelnut.Hexp.t = Plus(Lam("x", Num, Var("x")), NumLit(1));
  let e': Hazelnut.Hexp.t = Hazelnut.mark_ana(ctx, Num, he);
  check(
    bool,
    "bad Plus operand gets marked somewhere",
    Hazelnut.Hexp.compare(e', he) == 0,
    false,
  );
};

// --------------- Ap analysed ---------------

// Ap synthesizes, so analysing proceeds via subsume. Ap f 1 where
// f : Num→Num synthesizes Num; analysis against Num succeeds markless.
let test_ana_ap_markless = () => {
  let ctx: typctx = TypCtx.singleton("f", Hazelnut.Htyp.Arrow(Num, Num));
  let he: Hazelnut.Hexp.t = Ap(Var("f"), NumLit(1));
  let e': Hazelnut.Hexp.t = Hazelnut.mark_ana(ctx, Num, he);
  check(hexp_typ, "Ap well-typed markless", e', he);
};

// Ap against an arrow type whose synth is Num → inconsistent.
let test_ana_ap_inconsistent = () => {
  let ctx: typctx = TypCtx.singleton("f", Hazelnut.Htyp.Arrow(Num, Num));
  let he: Hazelnut.Hexp.t = Ap(Var("f"), NumLit(1));
  let e': Hazelnut.Hexp.t = Hazelnut.mark_ana(ctx, Arrow(Num, Num), he);
  check(
    hexp_typ,
    "Ap:Num at arrow is Inconsistent",
    e',
    Mark(Ap(Var("f"), NumLit(1)), Inconsistent),
  );
};

let ana_tests = [
  ("subsume_num", `Quick, test_subsume_num),
  ("subsume_num_against_hole", `Quick, test_subsume_num_against_hole),
  ("subsume_hole_typed_var", `Quick, test_subsume_hole_typed_var),
  ("subsume_compound_plus", `Quick, test_subsume_compound_plus),
  ("incon_num_at_arrow", `Quick, test_incon_num_at_arrow),
  ("incon_plus_at_arrow", `Quick, test_incon_plus_at_arrow),
  ("mkalam1_simple", `Quick, test_mkalam1_simple),
  ("mkalam1_at_hole", `Quick, test_mkalam1_at_hole),
  ("mkalam1_nested", `Quick, test_mkalam1_nested),
  ("mkalam3_incon_annotation", `Quick, test_mkalam3_incon_annotation),
  (
    "mkalam3_num_vs_arrow_annotation",
    `Quick,
    test_mkalam3_num_vs_arrow_annotation,
  ),
  ("lam_at_num_inconsistent", `Quick, test_lam_at_num_inconsistent),
  ("ana_plus_bad_operand", `Quick, test_ana_plus_bad_operand),
  ("ana_ap_markless", `Quick, test_ana_ap_markless),
  ("ana_ap_inconsistent", `Quick, test_ana_ap_inconsistent),
];
