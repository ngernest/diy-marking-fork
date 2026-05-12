module Htyp: {
  [@deriving (sexp, compare, show({with_path: false}))]
  type t =
    | Arrow(t, t)
    | Num
    | Hole;
};

module Ztyp: {
  [@deriving (sexp, compare, show({with_path: false}))]
  type t =
    | Cursor(Htyp.t)
    | LArrow(t, Htyp.t)
    | RArrow(Htyp.t, t);
};

module Mark: {
  [@deriving (sexp, compare, show({with_path: false}))]
  type t =
    | Free
    | NonArrowAp
    | LamAscIncon
    | Inconsistent;
};

module Hexp: {
  [@deriving (sexp, compare, show({with_path: false}))]
  type t =
    | Var(string) // x
    | NumLit(int) // n
    | Plus(t, t) // e + e
    | Lam(string, Htyp.t, t) // λx:τ.e
    | Ap(t, t) // e e
    | Asc(t, Htyp.t) // e : τ
    | EHole // empty hole
    | Mark(t, Mark.t); // marked expression
};

module Zexp: {
  [@deriving (sexp, compare, show({with_path: false}))]
  type t =
    | Cursor(Hexp.t)
    | LPlus(t, Hexp.t)
    | RPlus(Hexp.t, t)
    | LLam(string, Ztyp.t, Hexp.t)
    | RLam(string, Htyp.t, t)
    | LAsc(t, Htyp.t)
    | RAsc(Hexp.t, Ztyp.t)
    | LAp(t, Hexp.t)
    | RAp(Hexp.t, t)
    | Mark(t, Mark.t);
};

module Child: {
  [@deriving (sexp, compare)]
  type t =
    | One
    | Two;
};

module Dir: {
  [@deriving (sexp, compare)]
  type t =
    | Child(Child.t)
    | Parent;
};

module Shape: {
  [@deriving (sexp, compare)]
  type t =
    | Arrow
    | Num
    | Var(string)
    | NumLit(int)
    | Plus
    | Lam(string)
    | Asc
    | Ap;
};

module Action: {
  [@deriving (sexp, compare)]
  type t =
    | Move(Dir.t)
    | Construct(Shape.t)
    | Del;
};

module TypCtx: {
  type t('a) = Map.Make(String).t('a);
  let empty: t('a);
};
type typctx = TypCtx.t(Htyp.t);

exception Unimplemented;

let matched_arrow_typ: Htyp.t => option((Htyp.t, Htyp.t));
let type_consistent: (Htyp.t, Htyp.t) => bool;
let erase_typ: Ztyp.t => Htyp.t;
let erase_exp: Zexp.t => Hexp.t;
let mark_syn: (typctx, Hexp.t) => (Hexp.t, Htyp.t);
let mark_ana: (typctx, Htyp.t, Hexp.t) => Hexp.t;
let move_typ: (Ztyp.t, Dir.t) => Ztyp.t;
let move_action: (Zexp.t, Dir.t) => Zexp.t;
let typ_action: (Ztyp.t, Action.t) => Ztyp.t;
let syn_action: (Zexp.t, Action.t) => Zexp.t;
let fold_zexp_mexp: (Zexp.t, Hexp.t) => Zexp.t;
