open Alcotest;

let () =
  run(
    "Hazelnut_tests",
    [
      ("helpers", Test_helpers.helpers_tests),
      ("erase_exp", Test_erase_exp.erase_exp_tests),
      ("syn", Test_syn.syn_tests),
      ("ana", Test_ana.ana_tests),
      ("type_action", Test_type_action.type_action_tests),
      ("syn_action", Test_syn_action.syn_action_tests),
      ("properties", Test_properties.properties_tests),
      ("sample", Test_sample.sample_tests),
      ("qcheck", Test_qcheck.qcheck_tests),
    ],
  );
