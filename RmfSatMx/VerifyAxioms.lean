import RmfSatMx

/-!
# Trusted Computing Base (TCB) Axiom Audit

Runs Lean's kernel `#print axioms` command on headline theorems in `lean-rmf-sat-mx`
to certify that NO theorem depends on `sorryAx`, `Lean.ofReduceBool`,
`Lean.trustCompiler`, or any custom axioms.

Run via:
```bash
lake env lean RmfSatMx/VerifyAxioms.lean
```
-/

#print axioms RmfSatMx.ultra_vires_iff_exceeds_statute
#print axioms RmfSatMx.constitutional_supremacy_blocks_burden
#print axioms RmfSatMx.effective_tax_capped_by_statute
#print axioms RmfSatMx.steady_earner_rmf_3_13_7_lawful
#print axioms RmfSatMx.lumpy_earner_rmf_3_13_7_creates_excess_burden
#print axioms RmfSatMx.lumpy_earner_rmf_3_13_7_ultra_vires
#print axioms RmfSatMx.timely_aclaracion_restores_invoicing_next_day
#print axioms RmfSatMx.missed_40_day_window_triggers_permanent_cancellation
#print axioms RmfSatMx.favorable_resolution_restores_active
#print axioms RmfSatMx.cancelled_csd_can_be_reissued_after_cure
#print axioms RmfSatMx.invalid_export_triggers_16_pct_iva
