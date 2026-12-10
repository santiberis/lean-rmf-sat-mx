/-
  RmfSatMx/ResicoRMF.lean

  Formal verification of the RESICO Personas Físicas Lumpiness Asymmetry:
  - LISR Art. 113-E (monthly rate brackets: 1.00% to 2.50%)
  - LISR Art. 113-F (annual reconciliation table: 1.00% to 2.50%, $3,500,000 MXN cap)
  - RMF 2026 Regla 3.13.7 (exemption from annual return, making monthly
    payments definitive)

  Key proven results:
  1. For a steady earner (constant monthly income `m` with `12 * m ≤ 3,500,000`),
     RMF Regla 3.13.7 produces the EXACT same tax as LISR Art. 113-F — a pure
     compliance benefit (lawful under CFF Art. 33 fr. I inc. g)).
  2. For a lumpy earner (constructive witness: `$600,000` in 1 month + `$0` in
     11 months), RMF Regla 3.13.7 imposes `$15,000 MXN` (2.50%) vs. `$6,600 MXN`
     (1.10%) under LISR Art. 113-F — an `$8,400 MXN` excess burden, proving
     `¬ rmfLawful` and `isUltraVires` if enforced mandatorily without allowing
     annual statutory reconciliation.

  100% core Lean 4.36.0 (zero Mathlib, zero sorry, zero native_decide).
-/

import RmfSatMx.Hierarchy

namespace RmfSatMx

/-- RESICO Personas Físicas statutory annual revenue cap in MXN (LISR Art. 113-E). -/
def resicoAnnualCapMxn : Nat := 3500000

/--
  LISR Art. 113-E monthly tax rate in basis points (100 bps = 1.00%).
  Monthly brackets (whole MXN):
  - ≤ 25,000      → 100 bps (1.00%)
  - ≤ 50,000      → 110 bps (1.10%)
  - ≤ 83,333      → 150 bps (1.50%)  [floor(1,000,000 / 12)]
  - ≤ 208,333     → 200 bps (2.00%)  [floor(2,500,000 / 12)]
  - > 208,333     → 250 bps (2.50%)
-/
def monthlyRateBps (incomeMxn : Nat) : Nat :=
  if incomeMxn ≤ 25000 then 100
  else if incomeMxn ≤ 50000 then 110
  else if incomeMxn ≤ 83333 then 150
  else if incomeMxn ≤ 208333 then 200
  else 250

/--
  LISR Art. 113-F annual tax rate in basis points (100 bps = 1.00%).
  Annual brackets (whole MXN):
  - ≤ 300,000     → 100 bps (1.00%)
  - ≤ 600,000     → 110 bps (1.10%)
  - ≤ 1,000,000   → 150 bps (1.50%)
  - ≤ 2,500,000   → 200 bps (2.00%)
  - > 2,500,000   → 250 bps (2.50%)
-/
def annualRateBps (annualIncomeMxn : Nat) : Nat :=
  if annualIncomeMxn ≤ 300000 then 100
  else if annualIncomeMxn ≤ 600000 then 110
  else if annualIncomeMxn ≤ 1000000 then 150
  else if annualIncomeMxn ≤ 2500000 then 200
  else 250

/-- Exact tax in basis-point-pesos (10,000 units = $1.00 MXN), avoiding integer truncation. -/
def taxBps (incomeMxn rateBps : Nat) : Nat :=
  incomeMxn * rateBps

/-- Whole-MXN tax payable (truncated to whole pesos). -/
def taxMxn (incomeMxn rateBps : Nat) : Nat :=
  (incomeMxn * rateBps) / 10000

/-- Sum of monthly incomes across a ledger. -/
def totalIncome : List Nat → Nat
  | []      => 0
  | m :: ms => m + totalIncome ms

/-- Total annual tax in basis-point-pesos under RMF Regla 3.13.7 (definitive monthly payments). -/
def rmf3137TotalTaxBps : List Nat → Nat
  | []      => 0
  | m :: ms => taxBps m (monthlyRateBps m) + rmf3137TotalTaxBps ms

/-- Total annual tax in whole MXN under RMF Regla 3.13.7 (definitive monthly payments). -/
def rmf3137TotalTaxMxn : List Nat → Nat
  | []      => 0
  | m :: ms => taxMxn m (monthlyRateBps m) + rmf3137TotalTaxMxn ms

/-- Total annual tax in basis-point-pesos under LISR Art. 113-F (annual reconciliation). -/
def lisr113FAnnualTaxBps (months : List Nat) : Nat :=
  let total := totalIncome months
  taxBps total (annualRateBps total)

/-- Total annual tax in whole MXN under LISR Art. 113-F (annual reconciliation). -/
def lisr113FAnnualTaxMxn (months : List Nat) : Nat :=
  let total := totalIncome months
  taxMxn total (annualRateBps total)

/-- RESICO statutory eligibility based on annual revenue cap ($3,500,000 MXN). -/
def resicoEligible (months : List Nat) : Bool :=
  decide (totalIncome months ≤ resicoAnnualCapMxn)

/-- Fiscal effect of LISR Art. 113-F in exact basis-point-pesos. -/
def lisr113FEffectBps (months : List Nat) : TaxRuleEffect :=
  { taxPayable := lisr113FAnnualTaxBps months, eligible := resicoEligible months }

/-- Fiscal effect of RMF Regla 3.13.7 in exact basis-point-pesos. -/
def rmf3137EffectBps (months : List Nat) : TaxRuleEffect :=
  { taxPayable := rmf3137TotalTaxBps months, eligible := resicoEligible months }

/-- Fiscal effect of LISR Art. 113-F in whole MXN. -/
def lisr113FEffectMxn (months : List Nat) : TaxRuleEffect :=
  { taxPayable := lisr113FAnnualTaxMxn months, eligible := resicoEligible months }

/-- Fiscal effect of RMF Regla 3.13.7 in whole MXN. -/
def rmf3137EffectMxn (months : List Nat) : TaxRuleEffect :=
  { taxPayable := rmf3137TotalTaxMxn months, eligible := resicoEligible months }

/-- A steady 12-month ledger earning exact constant income `m` each month. -/
def steadyLedger (m : Nat) : List Nat :=
  [m, m, m, m, m, m, m, m, m, m, m, m]

/--
  Constructive lumpy-earner witness:
  A consultant or seasonal earner bills `$600,000 MXN` in Month 1 and `$0` in Months 2–12.
-/
def lumpyWitness : List Nat :=
  [600000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

/-- Theorem 9: Monthly and annual RESICO rate brackets align identically for constant monthly income. -/
theorem monthly_eq_annual_rate_for_steady (m : Nat) :
    monthlyRateBps m = annualRateBps (12 * m) := by
  unfold monthlyRateBps annualRateBps
  repeat (first | split | rfl | omega)

/-- Theorem 10: Steady earners pay the exact same tax under RMF Regla 3.13.7 and LISR Art. 113-F. -/
theorem steady_earner_rmf_3_13_7_neutral (m : Nat) :
    rmf3137TotalTaxBps (steadyLedger m) = lisr113FAnnualTaxBps (steadyLedger m) := by
  have hrate : monthlyRateBps m = annualRateBps (12 * m) := monthly_eq_annual_rate_for_steady m
  have htot : totalIncome (steadyLedger m) = 12 * m := by
    simp [steadyLedger, totalIncome]
    omega
  have hrmf : rmf3137TotalTaxBps (steadyLedger m) = 12 * (m * monthlyRateBps m) := by
    simp [steadyLedger, rmf3137TotalTaxBps, taxBps]
    omega
  simp only [lisr113FAnnualTaxBps, taxBps]
  rw [htot, hrmf, ← hrate, Nat.mul_assoc]

/-- Theorem 11: For steady earners, RMF Regla 3.13.7 is strictly lawful under CFF Art. 33 fr. I inc. g). -/
theorem steady_earner_rmf_3_13_7_lawful (m : Nat) :
    rmfLawful (lisr113FEffectBps (steadyLedger m)) (rmf3137EffectBps (steadyLedger m)) := by
  unfold rmfLawful lisr113FEffectBps rmf3137EffectBps
  constructor
  · exact Nat.le_of_eq (steady_earner_rmf_3_13_7_neutral m)
  · intro h
    exact h

/-- Theorem 12: Concrete evaluation — lumpy witness pays $15,000 MXN (2.5%) under RMF Regla 3.13.7. -/
theorem lumpy_witness_rmf_tax_eq_15000 :
    rmf3137TotalTaxMxn lumpyWitness = 15000 := by
  rfl

/-- Theorem 13: Concrete evaluation — lumpy witness pays $6,600 MXN (1.1%) under LISR Art. 113-F. -/
theorem lumpy_witness_lisr_tax_eq_6600 :
    lisr113FAnnualTaxMxn lumpyWitness = 6600 := by
  rfl

/--
  Theorem 14: Lumpy-earner excess burden theorem.
  Earning `$600,000` in 1 month + `$0` in 11 months creates an exact `$8,400 MXN`
  excess tax burden under RMF Regla 3.13.7 vs. LISR Art. 113-F, proving
  `¬ rmfLawful` under CFF Art. 33 fr. I inc. g) & CPEUM Art. 31 fr. IV.
-/
theorem lumpy_earner_rmf_3_13_7_creates_excess_burden :
    rmf3137TotalTaxMxn lumpyWitness = lisr113FAnnualTaxMxn lumpyWitness + 8400 ∧
    ¬ rmfLawful (lisr113FEffectMxn lumpyWitness) (rmf3137EffectMxn lumpyWitness) := by
  constructor
  · rfl
  · apply constitutional_supremacy_blocks_burden
    show rmf3137TotalTaxMxn lumpyWitness > lisr113FAnnualTaxMxn lumpyWitness
    rw [lumpy_witness_rmf_tax_eq_15000, lumpy_witness_lisr_tax_eq_6600]
    omega

/-- Theorem 15: RMF Regla 3.13.7 is *ultra vires* for the lumpy-earner witness if made mandatory. -/
theorem lumpy_earner_rmf_3_13_7_ultra_vires :
    isUltraVires (lisr113FEffectMxn lumpyWitness) (rmf3137EffectMxn lumpyWitness) := by
  rw [ultra_vires_iff_exceeds_statute]
  exact lumpy_earner_rmf_3_13_7_creates_excess_burden.2

/-- Theorem 16: Monthly RESICO rate schedule is monotone non-decreasing. -/
theorem monthly_rate_monotone {a b : Nat} (h : a ≤ b) :
    monthlyRateBps a ≤ monthlyRateBps b := by
  unfold monthlyRateBps
  repeat (first | split | omega)

/-- Theorem 17: Annual RESICO rate schedule is monotone non-decreasing. -/
theorem annual_rate_monotone {a b : Nat} (h : a ≤ b) :
    annualRateBps a ≤ annualRateBps b := by
  unfold annualRateBps
  repeat (first | split | omega)

end RmfSatMx
