module Hazelnut = Hazelnut_lib.Hazelnut;
open Alcotest;
open Test_interface;

// =====================================================================
// Cursor erasure tests (Hazelnut 2017, Appendix A.2.2, with marking
// calculus extensions for Lam-annotation zippers and Mark zippers).
//
// For each rule we exercise at least one case where the sibling subterm
// is a compound expression, because a common student bug is to erase
// only on "leaf" forms and leave inner cursors unchanged.
// =====================================================================

// EETop: erase(▶e◀) = e
let test_eetop_1 = () => {
  let ze: Hazelnut.Zexp.t = Cursor(Var("x"));
  let given: Hazelnut.Hexp.t = Hazelnut.erase_exp(ze);
  let expected: Hazelnut.Hexp.t = Var("x");
  check(hexp_typ, "same Hazelnut.Hexp.t", given, expected);
};

let test_eetop_2 = () => {
  let ze: Hazelnut.Zexp.t = Cursor(EHole);
  let given: Hazelnut.Hexp.t = Hazelnut.erase_exp(ze);
  let expected: Hazelnut.Hexp.t = EHole;
  check(hexp_typ, "same Hazelnut.Hexp.t", given, expected);
};

// Large subject under the cursor; erase should not recurse.
let test_eetop_3 = () => {
  let big: Hazelnut.Hexp.t =
    Asc(
      Lam("f", Arrow(Num, Num), Ap(Var("f"), Plus(NumLit(1), NumLit(2)))),
      Arrow(Arrow(Num, Num), Num),
    );
  let ze: Hazelnut.Zexp.t = Cursor(big);
  check(hexp_typ, "same Hazelnut.Hexp.t", Hazelnut.erase_exp(ze), big);
};

// EEAscL
let test_eeascl_1 = () => {
  let ze: Hazelnut.Zexp.t =
    LAsc(Cursor(Lam("f", Num, NumLit(1))), Arrow(Num, Num));
  let given: Hazelnut.Hexp.t = Hazelnut.erase_exp(ze);
  let expected: Hazelnut.Hexp.t =
    Asc(Lam("f", Num, NumLit(1)), Arrow(Num, Num));
  check(hexp_typ, "same Hazelnut.Hexp.t", given, expected);
};

let test_eeascl_2 = () => {
  let ze: Hazelnut.Zexp.t =
    LAsc(RLam("f", Num, Cursor(NumLit(1))), Arrow(Num, Num));
  let given: Hazelnut.Hexp.t = Hazelnut.erase_exp(ze);
  let expected: Hazelnut.Hexp.t =
    Asc(Lam("f", Num, NumLit(1)), Arrow(Num, Num));
  check(hexp_typ, "same Hazelnut.Hexp.t", given, expected);
};

// Compound sibling: Plus nested deeply inside a Lam inside an LAsc.
let test_eeascl_3 = () => {
  let ze: Hazelnut.Zexp.t =
    LAsc(
      RLam("x", Num, LPlus(Cursor(Var("x")), NumLit(1))),
      Arrow(Num, Num),
    );
  let given: Hazelnut.Hexp.t = Hazelnut.erase_exp(ze);
  let expected: Hazelnut.Hexp.t =
    Asc(Lam("x", Num, Plus(Var("x"), NumLit(1))), Arrow(Num, Num));
  check(hexp_typ, "same Hazelnut.Hexp.t", given, expected);
};

// EEAscR
let test_eeascr_1 = () => {
  let ze: Hazelnut.Zexp.t =
    RAsc(Lam("f", Num, NumLit(1)), Cursor(Arrow(Num, Num)));
  let given: Hazelnut.Hexp.t = Hazelnut.erase_exp(ze);
  let expected: Hazelnut.Hexp.t =
    Asc(Lam("f", Num, NumLit(1)), Arrow(Num, Num));
  check(hexp_typ, "same Hazelnut.Hexp.t", given, expected);
};

let test_eeascr_2 = () => {
  let ze: Hazelnut.Zexp.t = RAsc(Mark(Var("y"), Free), Cursor(Hole));
  let given: Hazelnut.Hexp.t = Hazelnut.erase_exp(ze);
  let expected: Hazelnut.Hexp.t = Asc(Mark(Var("y"), Free), Hole);
  check(hexp_typ, "same Hazelnut.Hexp.t", given, expected);
};

// The type zipper is itself non-trivial: LArrow inside RArrow.
let test_eeascr_3 = () => {
  let ze: Hazelnut.Zexp.t =
    RAsc(
      Lam("f", Arrow(Num, Num), Ap(Var("f"), NumLit(1))),
      LArrow(RArrow(Num, Cursor(Num)), Num),
    );
  let given: Hazelnut.Hexp.t = Hazelnut.erase_exp(ze);
  let expected: Hazelnut.Hexp.t =
    Asc(
      Lam("f", Arrow(Num, Num), Ap(Var("f"), NumLit(1))),
      Arrow(Arrow(Num, Num), Num),
    );
  check(hexp_typ, "same Hazelnut.Hexp.t", given, expected);
};

// EELamL — cursor inside the Lam's annotation
let test_eelaml_1 = () => {
  let ze: Hazelnut.Zexp.t = LLam("f", Cursor(Num), NumLit(1));
  let given: Hazelnut.Hexp.t = Hazelnut.erase_exp(ze);
  let expected: Hazelnut.Hexp.t = Lam("f", Num, NumLit(1));
  check(hexp_typ, "same Hazelnut.Hexp.t", given, expected);
};

let test_eelaml_2 = () => {
  let ze: Hazelnut.Zexp.t =
    LLam("f", LArrow(Cursor(Num), Num), Plus(NumLit(1), NumLit(2)));
  let given: Hazelnut.Hexp.t = Hazelnut.erase_exp(ze);
  let expected: Hazelnut.Hexp.t =
    Lam("f", Arrow(Num, Num), Plus(NumLit(1), NumLit(2)));
  check(hexp_typ, "same Hazelnut.Hexp.t", given, expected);
};

// EELamR — cursor inside the Lam's body
let test_eelamr_1 = () => {
  let ze: Hazelnut.Zexp.t = RLam("f", Num, Cursor(NumLit(1)));
  let given: Hazelnut.Hexp.t = Hazelnut.erase_exp(ze);
  let expected: Hazelnut.Hexp.t = Lam("f", Num, NumLit(1));
  check(hexp_typ, "same Hazelnut.Hexp.t", given, expected);
};

let test_eelamr_2 = () => {
  let ze: Hazelnut.Zexp.t =
    RLam(
      "f",
      Num,
      LPlus(RPlus(NumLit(1), Cursor(NumLit(1))), NumLit(2)),
    );
  let given: Hazelnut.Hexp.t = Hazelnut.erase_exp(ze);
  let expected: Hazelnut.Hexp.t =
    Lam("f", Num, Plus(Plus(NumLit(1), NumLit(1)), NumLit(2)));
  check(hexp_typ, "same Hazelnut.Hexp.t", given, expected);
};

// Nested lambdas
let test_eelamr_3 = () => {
  let ze: Hazelnut.Zexp.t =
    RLam(
      "f",
      Arrow(Num, Num),
      RLam("g", Num, Cursor(Ap(Var("f"), Var("g")))),
    );
  let given: Hazelnut.Hexp.t = Hazelnut.erase_exp(ze);
  let expected: Hazelnut.Hexp.t =
    Lam(
      "f",
      Arrow(Num, Num),
      Lam("g", Num, Ap(Var("f"), Var("g"))),
    );
  check(hexp_typ, "same Hazelnut.Hexp.t", given, expected);
};

// EEApL
let test_eeapl_1 = () => {
  let ze: Hazelnut.Zexp.t =
    LAp(Cursor(Lam("f", Num, NumLit(1))), Var("x"));
  let given: Hazelnut.Hexp.t = Hazelnut.erase_exp(ze);
  let expected: Hazelnut.Hexp.t = Ap(Lam("f", Num, NumLit(1)), Var("x"));
  check(hexp_typ, "same Hazelnut.Hexp.t", given, expected);
};

let test_eeapl_2 = () => {
  let ze: Hazelnut.Zexp.t =
    LAp(RLam("f", Num, RLam("g", Hole, Cursor(EHole))), Var("x"));
  let given: Hazelnut.Hexp.t = Hazelnut.erase_exp(ze);
  let expected: Hazelnut.Hexp.t =
    Ap(Lam("f", Num, Lam("g", Hole, EHole)), Var("x"));
  check(hexp_typ, "same Hazelnut.Hexp.t", given, expected);
};

// Non-cursor sibling is itself compound.
let test_eeapl_3 = () => {
  let ze: Hazelnut.Zexp.t =
    LAp(Cursor(Var("f")), Ap(Var("g"), Plus(NumLit(1), NumLit(2))));
  let given: Hazelnut.Hexp.t = Hazelnut.erase_exp(ze);
  let expected: Hazelnut.Hexp.t =
    Ap(Var("f"), Ap(Var("g"), Plus(NumLit(1), NumLit(2))));
  check(hexp_typ, "same Hazelnut.Hexp.t", given, expected);
};

// EEApR
let test_eeapr_1 = () => {
  let ze: Hazelnut.Zexp.t =
    RAp(Lam("f", Num, NumLit(1)), Cursor(Var("x")));
  let given: Hazelnut.Hexp.t = Hazelnut.erase_exp(ze);
  let expected: Hazelnut.Hexp.t = Ap(Lam("f", Num, NumLit(1)), Var("x"));
  check(hexp_typ, "same Hazelnut.Hexp.t", given, expected);
};

let test_eeapr_2 = () => {
  let ze: Hazelnut.Zexp.t =
    RAp(
      Lam("f", Num, NumLit(1)),
      LAsc(Mark(Cursor(NumLit(1)), Free), Hole),
    );
  let given: Hazelnut.Hexp.t = Hazelnut.erase_exp(ze);
  let expected: Hazelnut.Hexp.t =
    Ap(Lam("f", Num, NumLit(1)), Asc(Mark(NumLit(1), Free), Hole));
  check(hexp_typ, "same Hazelnut.Hexp.t", given, expected);
};

// EEPlusL
let test_eeplusl_1 = () => {
  let ze: Hazelnut.Zexp.t = LPlus(Cursor(Var("x")), Var("y"));
  let given: Hazelnut.Hexp.t = Hazelnut.erase_exp(ze);
  let expected: Hazelnut.Hexp.t = Plus(Var("x"), Var("y"));
  check(hexp_typ, "same Hazelnut.Hexp.t", given, expected);
};

let test_eeplusl_2 = () => {
  let ze: Hazelnut.Zexp.t =
    LPlus(
      RLam("f", Num, RPlus(NumLit(1), Cursor(NumLit(2)))),
      Var("y"),
    );
  let given: Hazelnut.Hexp.t = Hazelnut.erase_exp(ze);
  let expected: Hazelnut.Hexp.t =
    Plus(Lam("f", Num, Plus(NumLit(1), NumLit(2))), Var("y"));
  check(hexp_typ, "same Hazelnut.Hexp.t", given, expected);
};

// "Plus of Plusses" on both sides of the zipper.
let test_eeplusl_3 = () => {
  let ze: Hazelnut.Zexp.t =
    LPlus(
      LPlus(Cursor(NumLit(2)), NumLit(3)),
      Plus(NumLit(4), NumLit(5)),
    );
  let given: Hazelnut.Hexp.t = Hazelnut.erase_exp(ze);
  let expected: Hazelnut.Hexp.t =
    Plus(Plus(NumLit(2), NumLit(3)), Plus(NumLit(4), NumLit(5)));
  check(hexp_typ, "same Hazelnut.Hexp.t", given, expected);
};

// EEPlusR
let test_eeplusr_1 = () => {
  let ze: Hazelnut.Zexp.t = RPlus(Var("x"), Cursor(Var("y")));
  let given: Hazelnut.Hexp.t = Hazelnut.erase_exp(ze);
  let expected: Hazelnut.Hexp.t = Plus(Var("x"), Var("y"));
  check(hexp_typ, "same Hazelnut.Hexp.t", given, expected);
};

let test_eeplusr_2 = () => {
  let ze: Hazelnut.Zexp.t =
    RPlus(Var("x"), Mark(Mark(Cursor(Var("y")), Free), NonArrowAp));
  let given: Hazelnut.Hexp.t = Hazelnut.erase_exp(ze);
  let expected: Hazelnut.Hexp.t =
    Plus(Var("x"), Mark(Mark(Var("y"), Free), NonArrowAp));
  check(hexp_typ, "same Hazelnut.Hexp.t", given, expected);
};

// EEMark — cursor inside a mark wrapper
let test_eemark_1 = () => {
  let ze: Hazelnut.Zexp.t = Mark(Cursor(Lam("f", Num, NumLit(1))), Free);
  let given: Hazelnut.Hexp.t = Hazelnut.erase_exp(ze);
  let expected: Hazelnut.Hexp.t = Mark(Lam("f", Num, NumLit(1)), Free);
  check(hexp_typ, "same Hazelnut.Hexp.t", given, expected);
};

let test_eemark_2 = () => {
  let ze: Hazelnut.Zexp.t =
    Mark(LAp(Mark(Cursor(Var("f")), Free), Var("x")), NonArrowAp);
  let given: Hazelnut.Hexp.t = Hazelnut.erase_exp(ze);
  let expected: Hazelnut.Hexp.t =
    Mark(Ap(Mark(Var("f"), Free), Var("x")), NonArrowAp);
  check(hexp_typ, "same Hazelnut.Hexp.t", given, expected);
};

// Mixed deep zipper that threads through every non-leaf form.
let test_ee_mixed_deep = () => {
  let ze: Hazelnut.Zexp.t =
    LAp(
      RLam(
        "f",
        Arrow(Num, Num),
        RPlus(
          Ap(Var("f"), NumLit(1)),
          Mark(
            LAsc(
              RLam("x", Num, Cursor(Var("x"))),
              Arrow(Num, Num),
            ),
            Free,
          ),
        ),
      ),
      NumLit(2),
    );
  let given: Hazelnut.Hexp.t = Hazelnut.erase_exp(ze);
  let expected: Hazelnut.Hexp.t =
    Ap(
      Lam(
        "f",
        Arrow(Num, Num),
        Plus(
          Ap(Var("f"), NumLit(1)),
          Mark(
            Asc(
              Lam("x", Num, Var("x")),
              Arrow(Num, Num),
            ),
            Free,
          ),
        ),
      ),
      NumLit(2),
    );
  check(hexp_typ, "same Hazelnut.Hexp.t", given, expected);
};

let erase_exp_tests = [
  ("test_eetop_1", `Quick, test_eetop_1),
  ("test_eetop_2", `Quick, test_eetop_2),
  ("test_eetop_3", `Quick, test_eetop_3),
  ("test_eeascl_1", `Quick, test_eeascl_1),
  ("test_eeascl_2", `Quick, test_eeascl_2),
  ("test_eeascl_3", `Quick, test_eeascl_3),
  ("test_eeascr_1", `Quick, test_eeascr_1),
  ("test_eeascr_2", `Quick, test_eeascr_2),
  ("test_eeascr_3", `Quick, test_eeascr_3),
  ("test_eelaml_1", `Quick, test_eelaml_1),
  ("test_eelaml_2", `Quick, test_eelaml_2),
  ("test_eelamr_1", `Quick, test_eelamr_1),
  ("test_eelamr_2", `Quick, test_eelamr_2),
  ("test_eelamr_3", `Quick, test_eelamr_3),
  ("test_eeapl_1", `Quick, test_eeapl_1),
  ("test_eeapl_2", `Quick, test_eeapl_2),
  ("test_eeapl_3", `Quick, test_eeapl_3),
  ("test_eeapr_1", `Quick, test_eeapr_1),
  ("test_eeapr_2", `Quick, test_eeapr_2),
  ("test_eeplusl_1", `Quick, test_eeplusl_1),
  ("test_eeplusl_2", `Quick, test_eeplusl_2),
  ("test_eeplusl_3", `Quick, test_eeplusl_3),
  ("test_eeplusr_1", `Quick, test_eeplusr_1),
  ("test_eeplusr_2", `Quick, test_eeplusr_2),
  ("test_eemark_1", `Quick, test_eemark_1),
  ("test_eemark_2", `Quick, test_eemark_2),
  ("test_ee_mixed_deep", `Quick, test_ee_mixed_deep),
];
