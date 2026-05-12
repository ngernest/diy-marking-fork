open Alcotest;
open Test_interface;
module Hazelnut = Hazelnut_lib.Hazelnut;

// =====================================================================
// typ_action tests (Hazelnut 2017, Appendix A.3.1 + the decoupled
// marking-action calculus).
//
// typ_action is total, so invalid actions return the input unchanged.
// We exercise Move (delegates to move_typ), Del, Construct(Num),
// Construct(Arrow), and zipper recursion through LArrow / RArrow.
// =====================================================================

// --- TMArrChild1 / Child2 ---

let test_tmarrchild1 = () =>
  check(
    ztyp_typ,
    "▶Num→Hole◀ --child1--> ▶Num◀ → Hole",
    Hazelnut.typ_action(Cursor(Arrow(Num, Hole)), Move(Child(One))),
    LArrow(Cursor(Num), Hole),
  );

let test_tmarrchild2 = () =>
  check(
    ztyp_typ,
    "▶Num→Hole◀ --child2--> Num → ▶Hole◀",
    Hazelnut.typ_action(Cursor(Arrow(Num, Hole)), Move(Child(Two))),
    RArrow(Num, Cursor(Hole)),
  );

// --- TMArrParent1 / Parent2 ---

let test_tmarrparent1 = () =>
  check(
    ztyp_typ,
    "▶Num◀ → Hole --parent--> ▶Num→Hole◀",
    Hazelnut.typ_action(LArrow(Cursor(Num), Hole), Move(Parent)),
    Cursor(Arrow(Num, Hole)),
  );

let test_tmarrparent2 = () =>
  check(
    ztyp_typ,
    "Num → ▶Hole◀ --parent--> ▶Num→Hole◀",
    Hazelnut.typ_action(RArrow(Num, Cursor(Hole)), Move(Parent)),
    Cursor(Arrow(Num, Hole)),
  );

// --- TADel ---

let test_tadel_num = () =>
  check(
    ztyp_typ,
    "del Num = Hole",
    Hazelnut.typ_action(Cursor(Num), Del),
    Cursor(Hole),
  );

let test_tadel_arrow = () =>
  check(
    ztyp_typ,
    "del arrow = Hole",
    Hazelnut.typ_action(Cursor(Arrow(Num, Num)), Del),
    Cursor(Hole),
  );

// --- TAConArrow ---

let test_taconarrow_hole = () =>
  check(
    ztyp_typ,
    "construct arrow on Hole = Hole → ▶Hole◀",
    Hazelnut.typ_action(Cursor(Hole), Construct(Arrow)),
    Cursor(Arrow(Hole, Hole)),
  );

let test_taconarrow_num = () =>
  check(
    ztyp_typ,
    "construct arrow on Num = Num → ▶Hole◀",
    Hazelnut.typ_action(Cursor(Num), Construct(Arrow)),
    Cursor(Arrow(Num, Hole)),
  );

// --- TAConNum ---

let test_taconnum_hole = () =>
  check(
    ztyp_typ,
    "construct Num on Hole = ▶Num◀",
    Hazelnut.typ_action(Cursor(Hole), Construct(Num)),
    Cursor(Num),
  );

// --- TAZipArrL / ArrR ---

let test_tazip_larrow = () =>
  check(
    ztyp_typ,
    "zipper through LArrow",
    Hazelnut.typ_action(LArrow(Cursor(Hole), Num), Construct(Num)),
    LArrow(Cursor(Num), Num),
  );

let test_tazip_rarrow = () =>
  check(
    ztyp_typ,
    "zipper through RArrow",
    Hazelnut.typ_action(RArrow(Num, Cursor(Hole)), Construct(Num)),
    RArrow(Num, Cursor(Num)),
  );

// Deeper zipper recursion.
let test_tazip_deep = () =>
  check(
    ztyp_typ,
    "zipper through LArrow + RArrow",
    Hazelnut.typ_action(
      LArrow(RArrow(Num, Cursor(Hole)), Num),
      Construct(Arrow),
    ),
    LArrow(RArrow(Num, Cursor(Arrow(Hole, Hole))), Num),
  );

let type_action_tests = [
  ("tmarrchild1", `Quick, test_tmarrchild1),
  ("tmarrchild2", `Quick, test_tmarrchild2),
  ("tmarrparent1", `Quick, test_tmarrparent1),
  ("tmarrparent2", `Quick, test_tmarrparent2),
  ("tadel_num", `Quick, test_tadel_num),
  ("tadel_arrow", `Quick, test_tadel_arrow),
  ("taconarrow_hole", `Quick, test_taconarrow_hole),
  ("taconarrow_num", `Quick, test_taconarrow_num),
  ("taconnum_hole", `Quick, test_taconnum_hole),
  ("tazip_larrow", `Quick, test_tazip_larrow),
  ("tazip_rarrow", `Quick, test_tazip_rarrow),
  ("tazip_deep", `Quick, test_tazip_deep),
];
