open Alcotest;
module Hazelnut = Hazelnut_lib.Hazelnut;

let hexp_eq = (he1: Hazelnut.Hexp.t, he2: Hazelnut.Hexp.t): bool =>
  Hazelnut.Hexp.compare(he1, he2) == 0;

let hexp_print = (e: Hazelnut.Hexp.t): string => Hazelnut.Hexp.show(e);

let hexp_typ = testable(Fmt.using(hexp_print, Fmt.string), hexp_eq);

let htyp_eq = (t1: Hazelnut.Htyp.t, t2: Hazelnut.Htyp.t): bool =>
  Hazelnut.Htyp.compare(t1, t2) == 0;

let htyp_print = (t: Hazelnut.Htyp.t): string => Hazelnut.Htyp.show(t);

let htyp_typ = testable(Fmt.using(htyp_print, Fmt.string), htyp_eq);

let htyp_opt_eq =
    (t1: option(Hazelnut.Htyp.t), t2: option(Hazelnut.Htyp.t)): bool =>
  switch (t1, t2) {
  | (Some(t1), Some(t2)) => Hazelnut.Htyp.compare(t1, t2) == 0
  | (None, None) => true
  | _ => false
  };

let htyp_opt_print = (t: option(Hazelnut.Htyp.t)): string =>
  switch (t) {
  | Some(t) => Hazelnut.Htyp.show(t)
  | None => "None"
  };

let htyp_opt_typ = testable(Fmt.using(htyp_opt_print, Fmt.string), htyp_opt_eq);

let htyp_pair_eq =
    (
      a: option((Hazelnut.Htyp.t, Hazelnut.Htyp.t)),
      b: option((Hazelnut.Htyp.t, Hazelnut.Htyp.t)),
    )
    : bool =>
  switch (a, b) {
  | (Some((t1, t2)), Some((t1', t2'))) =>
    Hazelnut.Htyp.compare(t1, t1') == 0
    && Hazelnut.Htyp.compare(t2, t2') == 0
  | (None, None) => true
  | _ => false
  };

let htyp_pair_print =
    (v: option((Hazelnut.Htyp.t, Hazelnut.Htyp.t))): string =>
  switch (v) {
  | Some((t1, t2)) =>
    "Some((" ++ Hazelnut.Htyp.show(t1) ++ ", " ++ Hazelnut.Htyp.show(t2) ++ "))"
  | None => "None"
  };

let htyp_pair_typ =
  testable(Fmt.using(htyp_pair_print, Fmt.string), htyp_pair_eq);

let zexp_eq = (ze1: Hazelnut.Zexp.t, ze2: Hazelnut.Zexp.t): bool =>
  Hazelnut.Zexp.compare(ze1, ze2) == 0;

let zexp_print = (ze: Hazelnut.Zexp.t): string => Hazelnut.Zexp.show(ze);

let zexp_typ = testable(Fmt.using(zexp_print, Fmt.string), zexp_eq);

let ztyp_eq = (zt1: Hazelnut.Ztyp.t, zt2: Hazelnut.Ztyp.t): bool =>
  Hazelnut.Ztyp.compare(zt1, zt2) == 0;

let ztyp_print = (zt: Hazelnut.Ztyp.t): string => Hazelnut.Ztyp.show(zt);

let ztyp_typ = testable(Fmt.using(ztyp_print, Fmt.string), ztyp_eq);

let hexp_htyp_eq =
    (
      a: (Hazelnut.Hexp.t, Hazelnut.Htyp.t),
      b: (Hazelnut.Hexp.t, Hazelnut.Htyp.t),
    )
    : bool => {
  let (e1, t1) = a;
  let (e2, t2) = b;
  Hazelnut.Hexp.compare(e1, e2) == 0 && Hazelnut.Htyp.compare(t1, t2) == 0;
};

let hexp_htyp_print =
    (p: (Hazelnut.Hexp.t, Hazelnut.Htyp.t)): string => {
  let (e, t) = p;
  "(" ++ Hazelnut.Hexp.show(e) ++ ", " ++ Hazelnut.Htyp.show(t) ++ ")";
};

let hexp_htyp =
  testable(Fmt.using(hexp_htyp_print, Fmt.string), hexp_htyp_eq);
