open Alcotest;
open Test_interface;
module Hazelnut = Hazelnut_lib.Hazelnut;

// =====================================================================
// Tests for helpers: matched_arrow_typ, type_consistent, erase_typ.
// These correspond to Fig. 4, Fig. 5, and Hazelnut A.2.1.
// =====================================================================

// --- Type consistency (Zhao et al. 2024, Fig. 4) ---
// τ ∼ τ' relates every type to Hole and to itself, decomposing over
// arrows. Note it is reflexive and symmetric but NOT transitive.

let test_consistent_num_num = () =>
  check(bool, "Num ∼ Num", Hazelnut.type_consistent(Num, Num), true);

let test_consistent_hole_num = () =>
  check(bool, "Hole ∼ Num", Hazelnut.type_consistent(Hole, Num), true);

let test_consistent_num_hole = () =>
  check(bool, "Num ∼ Hole", Hazelnut.type_consistent(Num, Hole), true);

let test_consistent_hole_hole = () =>
  check(bool, "Hole ∼ Hole", Hazelnut.type_consistent(Hole, Hole), true);

let test_consistent_arrow_arrow = () =>
  check(
    bool,
    "(Num→Num) ∼ (Num→Num)",
    Hazelnut.type_consistent(Arrow(Num, Num), Arrow(Num, Num)),
    true,
  );

let test_consistent_arrow_hole_domain = () =>
  check(
    bool,
    "(Hole→Num) ∼ (Num→Num)",
    Hazelnut.type_consistent(Arrow(Hole, Num), Arrow(Num, Num)),
    true,
  );

let test_consistent_arrow_hole_codomain = () =>
  check(
    bool,
    "(Num→Hole) ∼ (Num→Num)",
    Hazelnut.type_consistent(Arrow(Num, Hole), Arrow(Num, Num)),
    true,
  );

let test_consistent_hole_arrow = () =>
  check(
    bool,
    "Hole ∼ (Num→Num)",
    Hazelnut.type_consistent(Hole, Arrow(Num, Num)),
    true,
  );

let test_consistent_nested_arrows = () =>
  check(
    bool,
    "((Hole→Num)→Num) ∼ ((Num→Num)→Num)",
    Hazelnut.type_consistent(
      Arrow(Arrow(Hole, Num), Num),
      Arrow(Arrow(Num, Num), Num),
    ),
    true,
  );

let test_inconsistent_num_arrow = () =>
  check(
    bool,
    "Num ≁ (Num→Num)",
    Hazelnut.type_consistent(Num, Arrow(Num, Num)),
    false,
  );

let test_inconsistent_arrow_num = () =>
  check(
    bool,
    "(Num→Num) ≁ Num",
    Hazelnut.type_consistent(Arrow(Num, Num), Num),
    false,
  );

let test_inconsistent_arrow_mismatch = () =>
  check(
    bool,
    "(Num→Num) ≁ (Num→(Num→Num))",
    Hazelnut.type_consistent(
      Arrow(Num, Num),
      Arrow(Num, Arrow(Num, Num)),
    ),
    false,
  );

// --- Matched arrow types (Zhao et al. 2024, Fig. 5) ---

let test_matched_arrow_arrow = () =>
  check(
    htyp_pair_typ,
    "Arrow(Num,Hole) ▸→ Some(Num, Hole)",
    Hazelnut.matched_arrow_typ(Arrow(Num, Hole)),
    Some((Num, Hole)),
  );

let test_matched_arrow_hole = () =>
  check(
    htyp_pair_typ,
    "Hole ▸→ Some(Hole, Hole)",
    Hazelnut.matched_arrow_typ(Hole),
    Some((Hole, Hole)),
  );

let test_matched_arrow_num = () =>
  check(
    htyp_pair_typ,
    "Num ▸̸→ None",
    Hazelnut.matched_arrow_typ(Num),
    None,
  );

let test_matched_arrow_nested = () =>
  check(
    htyp_pair_typ,
    "((Num→Num)→Hole) ▸→ Some(Num→Num, Hole)",
    Hazelnut.matched_arrow_typ(Arrow(Arrow(Num, Num), Hole)),
    Some((Arrow(Num, Num), Hole)),
  );

// --- Type cursor erasure (Hazelnut 2017, Appendix A.2.1) ---

let test_erase_typ_cursor = () =>
  check(
    htyp_typ,
    "erase(Cursor(Num)) = Num",
    Hazelnut.erase_typ(Cursor(Num)),
    Hazelnut.Htyp.Num,
  );

let test_erase_typ_cursor_hole = () =>
  check(
    htyp_typ,
    "erase(Cursor(Hole)) = Hole",
    Hazelnut.erase_typ(Cursor(Hole)),
    Hazelnut.Htyp.Hole,
  );

let test_erase_typ_larrow = () =>
  check(
    htyp_typ,
    "erase(LArrow(Cursor(Num), Hole)) = Arrow(Num, Hole)",
    Hazelnut.erase_typ(LArrow(Cursor(Num), Hole)),
    Hazelnut.Htyp.Arrow(Num, Hole),
  );

let test_erase_typ_rarrow = () =>
  check(
    htyp_typ,
    "erase(RArrow(Num, Cursor(Hole))) = Arrow(Num, Hole)",
    Hazelnut.erase_typ(RArrow(Num, Cursor(Hole))),
    Hazelnut.Htyp.Arrow(Num, Hole),
  );

let test_erase_typ_nested = () =>
  check(
    htyp_typ,
    "erase nested LArrow inside RArrow",
    Hazelnut.erase_typ(RArrow(Num, LArrow(Cursor(Num), Hole))),
    Hazelnut.Htyp.Arrow(Num, Arrow(Num, Hole)),
  );

let test_erase_typ_deep = () =>
  check(
    htyp_typ,
    "erase deeply nested cursor",
    Hazelnut.erase_typ(LArrow(LArrow(Cursor(Hole), Num), Num)),
    Hazelnut.Htyp.Arrow(Arrow(Hole, Num), Num),
  );

let helpers_tests = [
  // type_consistent
  ("consistent_num_num", `Quick, test_consistent_num_num),
  ("consistent_hole_num", `Quick, test_consistent_hole_num),
  ("consistent_num_hole", `Quick, test_consistent_num_hole),
  ("consistent_hole_hole", `Quick, test_consistent_hole_hole),
  ("consistent_arrow_arrow", `Quick, test_consistent_arrow_arrow),
  ("consistent_arrow_hole_domain", `Quick, test_consistent_arrow_hole_domain),
  (
    "consistent_arrow_hole_codomain",
    `Quick,
    test_consistent_arrow_hole_codomain,
  ),
  ("consistent_hole_arrow", `Quick, test_consistent_hole_arrow),
  ("consistent_nested_arrows", `Quick, test_consistent_nested_arrows),
  ("inconsistent_num_arrow", `Quick, test_inconsistent_num_arrow),
  ("inconsistent_arrow_num", `Quick, test_inconsistent_arrow_num),
  ("inconsistent_arrow_mismatch", `Quick, test_inconsistent_arrow_mismatch),
  // matched_arrow_typ
  ("matched_arrow_arrow", `Quick, test_matched_arrow_arrow),
  ("matched_arrow_hole", `Quick, test_matched_arrow_hole),
  ("matched_arrow_num", `Quick, test_matched_arrow_num),
  ("matched_arrow_nested", `Quick, test_matched_arrow_nested),
  // erase_typ
  ("erase_typ_cursor", `Quick, test_erase_typ_cursor),
  ("erase_typ_cursor_hole", `Quick, test_erase_typ_cursor_hole),
  ("erase_typ_larrow", `Quick, test_erase_typ_larrow),
  ("erase_typ_rarrow", `Quick, test_erase_typ_rarrow),
  ("erase_typ_nested", `Quick, test_erase_typ_nested),
  ("erase_typ_deep", `Quick, test_erase_typ_deep),
];
