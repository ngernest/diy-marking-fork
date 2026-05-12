open Alcotest;
open Test_interface;
module Hazelnut = Hazelnut_lib.Hazelnut;

// =====================================================================
// syn_action tests (Hazelnut 2017, Appendix A.3.3, adapted to the
// decoupled marking action calculus described in Zhao et al. 2024, §3.2).
//
// Because marking happens as a post-pass, syn_action never fails:
// invalid actions simply return the input unchanged. The tests below
// exercise:
//
//   Movement (delegates to move_action)
//   Deletion
//   Construction at a hole cursor
//   Construction at a non-hole cursor (Asc / Ap / Plus)
//   Zipper recursion
// =====================================================================

// ---------- Movement ----------

let test_move_asc_child1 = () =>
  check(
    zexp_typ,
    "▶e:τ◀ --child1--> ▶e◀:τ",
    Hazelnut.syn_action(
      Cursor(Asc(NumLit(1), Num)),
      Move(Child(One)),
    ),
    LAsc(Cursor(NumLit(1)), Num),
  );

let test_move_asc_child2 = () =>
  check(
    zexp_typ,
    "▶e:τ◀ --child2--> e:▶τ◀",
    Hazelnut.syn_action(
      Cursor(Asc(NumLit(1), Num)),
      Move(Child(Two)),
    ),
    RAsc(NumLit(1), Cursor(Num)),
  );

let test_move_asc_parent_l = () =>
  check(
    zexp_typ,
    "▶e◀:τ --parent--> ▶e:τ◀",
    Hazelnut.syn_action(
      LAsc(Cursor(NumLit(1)), Num),
      Move(Parent),
    ),
    Cursor(Asc(NumLit(1), Num)),
  );

let test_move_asc_parent_r = () =>
  check(
    zexp_typ,
    "e:▶τ◀ --parent--> ▶e:τ◀",
    Hazelnut.syn_action(
      RAsc(NumLit(1), Cursor(Num)),
      Move(Parent),
    ),
    Cursor(Asc(NumLit(1), Num)),
  );

let test_move_lam_child1 = () =>
  check(
    zexp_typ,
    "▶λx:τ.e◀ --child1--> λx:▶τ◀.e",
    Hazelnut.syn_action(
      Cursor(Lam("x", Num, NumLit(1))),
      Move(Child(One)),
    ),
    LLam("x", Cursor(Num), NumLit(1)),
  );

let test_move_lam_child2 = () =>
  check(
    zexp_typ,
    "▶λx:τ.e◀ --child2--> λx:τ.▶e◀",
    Hazelnut.syn_action(
      Cursor(Lam("x", Num, NumLit(1))),
      Move(Child(Two)),
    ),
    RLam("x", Num, Cursor(NumLit(1))),
  );

let test_move_lam_parent_from_annot = () =>
  check(
    zexp_typ,
    "λx:▶τ◀.e --parent--> ▶λx:τ.e◀",
    Hazelnut.syn_action(
      LLam("x", Cursor(Num), NumLit(1)),
      Move(Parent),
    ),
    Cursor(Lam("x", Num, NumLit(1))),
  );

let test_move_lam_parent_from_body = () =>
  check(
    zexp_typ,
    "λx:τ.▶e◀ --parent--> ▶λx:τ.e◀",
    Hazelnut.syn_action(
      RLam("x", Num, Cursor(NumLit(1))),
      Move(Parent),
    ),
    Cursor(Lam("x", Num, NumLit(1))),
  );

let test_move_plus_child1 = () =>
  check(
    zexp_typ,
    "▶e+e◀ --child1--> ▶e◀+e",
    Hazelnut.syn_action(
      Cursor(Plus(NumLit(1), NumLit(2))),
      Move(Child(One)),
    ),
    LPlus(Cursor(NumLit(1)), NumLit(2)),
  );

let test_move_ap_parent = () =>
  check(
    zexp_typ,
    "▶e◀ e₂ --parent--> ▶e₁ e₂◀",
    Hazelnut.syn_action(
      LAp(Cursor(Var("f")), NumLit(1)),
      Move(Parent),
    ),
    Cursor(Ap(Var("f"), NumLit(1))),
  );

// ---------- Deletion ----------

let test_del_lit = () =>
  check(
    zexp_typ,
    "del ▶n◀ = ▶LM◀",
    Hazelnut.syn_action(Cursor(NumLit(7)), Del),
    Cursor(EHole),
  );

let test_del_plus = () =>
  check(
    zexp_typ,
    "del ▶e₁+e₂◀ = ▶LM◀",
    Hazelnut.syn_action(
      Cursor(Plus(NumLit(1), NumLit(2))),
      Del,
    ),
    Cursor(EHole),
  );

// Del inside a zipper works too — the expression under the cursor is
// replaced with a hole, but surrounding context is preserved.
let test_del_inside_plus = () =>
  check(
    zexp_typ,
    "del inside LPlus replaces the cursor target only",
    Hazelnut.syn_action(LPlus(Cursor(NumLit(1)), NumLit(2)), Del),
    LPlus(Cursor(EHole), NumLit(2)),
  );

// ---------- Construction at a hole ----------

let test_construct_var_on_hole = () =>
  check(
    zexp_typ,
    "▶LM◀ --construct var x--> ▶x◀",
    Hazelnut.syn_action(Cursor(EHole), Construct(Var("x"))),
    Cursor(Var("x")),
  );

let test_construct_numlit_on_hole = () =>
  check(
    zexp_typ,
    "▶LM◀ --construct lit 42--> ▶42◀",
    Hazelnut.syn_action(Cursor(EHole), Construct(NumLit(42))),
    Cursor(NumLit(42)),
  );

let test_construct_lam_on_hole = () => {
  // The exact position of the cursor in the constructed λ is up to
  // the implementation; we check the erasure and shape.
  let ze' = Hazelnut.syn_action(Cursor(EHole), Construct(Lam("x")));
  let e' = Hazelnut.erase_exp(ze');
  check(
    hexp_typ,
    "erase of constructed lambda = λx:Hole.LM",
    e',
    Lam("x", Hole, EHole),
  );
};

// ---------- Construction on a non-hole ----------

let test_construct_asc = () => {
  // ▶e◀ --construct asc--> e:▶Hole◀
  let ze: Hazelnut.Zexp.t = Cursor(NumLit(1));
  let ze' = Hazelnut.syn_action(ze, Construct(Asc));
  let e' = Hazelnut.erase_exp(ze');
  check(
    hexp_typ,
    "erase of constructed asc = n:Hole",
    e',
    Asc(NumLit(1), Hole),
  );
};

let test_construct_ap = () => {
  let ze: Hazelnut.Zexp.t = Cursor(Var("f"));
  let ze' = Hazelnut.syn_action(ze, Construct(Ap));
  let e' = Hazelnut.erase_exp(ze');
  check(
    hexp_typ,
    "erase of constructed Ap = f LM",
    e',
    Ap(Var("f"), EHole),
  );
};

let test_construct_plus = () => {
  let ze: Hazelnut.Zexp.t = Cursor(NumLit(1));
  let ze' = Hazelnut.syn_action(ze, Construct(Plus));
  let e' = Hazelnut.erase_exp(ze');
  check(
    hexp_typ,
    "erase of constructed Plus = n + LM",
    e',
    Plus(NumLit(1), EHole),
  );
};

// ---------- Zipper recursion ----------

// Action applied inside LPlus propagates through.
let test_zipper_inside_lplus = () => {
  let ze: Hazelnut.Zexp.t =
    LPlus(Cursor(EHole), Plus(NumLit(1), NumLit(2)));
  let ze' = Hazelnut.syn_action(ze, Construct(NumLit(3)));
  check(
    zexp_typ,
    "construct inside LPlus places the new NumLit at the cursor",
    ze',
    LPlus(Cursor(NumLit(3)), Plus(NumLit(1), NumLit(2))),
  );
};

// Action applied inside RAsc propagates into the type zipper.
let test_zipper_inside_rasc = () => {
  let ze: Hazelnut.Zexp.t = RAsc(NumLit(1), Cursor(Hole));
  let ze' = Hazelnut.syn_action(ze, Construct(Num));
  check(
    zexp_typ,
    "Construct(Num) through RAsc becomes Num",
    ze',
    RAsc(NumLit(1), Cursor(Num)),
  );
};

// Action applied inside RLam body
let test_zipper_inside_rlam = () => {
  let ze: Hazelnut.Zexp.t = RLam("x", Num, Cursor(EHole));
  let ze' = Hazelnut.syn_action(ze, Construct(Var("x")));
  check(
    zexp_typ,
    "construct var inside Lam body",
    ze',
    RLam("x", Num, Cursor(Var("x"))),
  );
};

// Action applied inside Mark zipper
let test_zipper_inside_mark = () => {
  let ze: Hazelnut.Zexp.t = Mark(Cursor(EHole), Free);
  let ze' = Hazelnut.syn_action(ze, Construct(NumLit(5)));
  check(
    zexp_typ,
    "construct inside Mark propagates",
    ze',
    Mark(Cursor(NumLit(5)), Free),
  );
};

let syn_action_tests = [
  ("move_asc_child1", `Quick, test_move_asc_child1),
  ("move_asc_child2", `Quick, test_move_asc_child2),
  ("move_asc_parent_l", `Quick, test_move_asc_parent_l),
  ("move_asc_parent_r", `Quick, test_move_asc_parent_r),
  ("move_lam_child1", `Quick, test_move_lam_child1),
  ("move_lam_child2", `Quick, test_move_lam_child2),
  ("move_lam_parent_from_annot", `Quick, test_move_lam_parent_from_annot),
  ("move_lam_parent_from_body", `Quick, test_move_lam_parent_from_body),
  ("move_plus_child1", `Quick, test_move_plus_child1),
  ("move_ap_parent", `Quick, test_move_ap_parent),
  ("del_lit", `Quick, test_del_lit),
  ("del_plus", `Quick, test_del_plus),
  ("del_inside_plus", `Quick, test_del_inside_plus),
  ("construct_var_on_hole", `Quick, test_construct_var_on_hole),
  ("construct_numlit_on_hole", `Quick, test_construct_numlit_on_hole),
  ("construct_lam_on_hole", `Quick, test_construct_lam_on_hole),
  ("construct_asc", `Quick, test_construct_asc),
  ("construct_ap", `Quick, test_construct_ap),
  ("construct_plus", `Quick, test_construct_plus),
  ("zipper_inside_lplus", `Quick, test_zipper_inside_lplus),
  ("zipper_inside_rasc", `Quick, test_zipper_inside_rasc),
  ("zipper_inside_rlam", `Quick, test_zipper_inside_rlam),
  ("zipper_inside_mark", `Quick, test_zipper_inside_mark),
];
