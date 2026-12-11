/-
  RmfSatMx/Hierarchy.lean

  Formalization of Mexico's Constitutional & Statutory Tax Normative Hierarchy:
  - CPEUM Art. 31 fr. IV (*Principio de Legalidad Tributaria* & *Proporcionalidad*)
  - CFF Art. 33 fr. I inc. g) (*Resolución Miscelánea Fiscal* may confer rights
    and administrative ease, but NEVER impose obligations or tax burdens beyond
    federal statutes such as LISR, LIVA, or CFF).

  100% core Lean 4.36.0 (zero Mathlib, zero sorry, zero native_decide).
-/

namespace RmfSatMx

/-- Normative rank in Mexico's federal tax legal order. -/
inductive NormRank where
  | cpeum          -- Constitución Política de los Estados Unidos Mexicanos
  | federalStatute -- Federal Tax Statutes (LISR, LIVA, CFF, LIEPS)
  | reglamento     -- Executive Regulations (RLISR, RLIVA, RCFF)
  | rmfRule        -- SAT Resolución Miscelánea Fiscal (RMF 2026)
  deriving DecidableEq, Repr

/-- Numeric precedence level (higher strictly outranks lower). -/
def NormRank.level : NormRank → Nat
  | .cpeum          => 3
  | .federalStatute => 2
  | .reglamento     => 1
  | .rmfRule        => 0

/-- Strict constitutional/statutory supremacy relation. -/
def NormRank.outranks (a b : NormRank) : Prop :=
  a.level > b.level

/-- Effective fiscal outcome of applying a tax rule to a taxpayer scenario. -/
structure TaxRuleEffect where
  taxPayable : Nat
  eligible   : Bool
  deriving DecidableEq, Repr

/--
  CFF Art. 33 fr. I inc. g) & CPEUM Art. 31 fr. IV legality predicate:
  An RMF rule is constitutionally valid iff it creates NO greater tax burden
  and NO stricter disqualification than the underlying federal statute.
-/
def rmfLawful (statute rmf : TaxRuleEffect) : Prop :=
  rmf.taxPayable ≤ statute.taxPayable ∧ (statute.eligible = true → rmf.eligible = true)

/--
  An RMF rule is *ultra vires* (unconstitutional under Art. 31 fr. IV CPEUM
  and illegal under CFF Art. 33 fr. I inc. g)) iff it either imposes a strictly
  higher tax burden OR disqualifies a taxpayer who is eligible under statute.
-/
def isUltraVires (statute rmf : TaxRuleEffect) : Prop :=
  rmf.taxPayable > statute.taxPayable ∨ (statute.eligible = true ∧ rmf.eligible = false)

/--
  Modeling assumption for enforceable tax under constitutional supremacy:
  assuming the taxpayer invokes the statutory cap when an RMF rule exceeds it
  (or elects an unchallenged taxpayer-favorable RMF benefit when lower), the
  modeled enforceable liability is `min statute.taxPayable rmf.taxPayable`.
-/
def enforceableTax (statute rmf : TaxRuleEffect) : Nat :=
  min statute.taxPayable rmf.taxPayable

/-- Theorem 1: CPEUM strictly outranks federal tax statutes. -/
theorem cpeum_outranks_statute :
    NormRank.outranks .cpeum .federalStatute := by
  simp [NormRank.outranks, NormRank.level]

/-- Theorem 2: Federal tax statutes (LISR/LIVA/CFF) strictly outrank SAT RMF rules. -/
theorem statute_outranks_rmf :
    NormRank.outranks .federalStatute .rmfRule := by
  simp [NormRank.outranks, NormRank.level]

/-- Theorem 3: Normative supremacy is transitive across the legal hierarchy. -/
theorem normRank_outranks_trans {a b c : NormRank}
    (hab : NormRank.outranks a b) (hbc : NormRank.outranks b c) :
    NormRank.outranks a c := by
  unfold NormRank.outranks at *
  omega

/--
  Theorem 4: Equivalence between *ultra vires* and failure of `rmfLawful`
  under CFF Art. 33 fr. I inc. g) and CPEUM Art. 31 fr. IV.
-/
theorem ultra_vires_iff_exceeds_statute (statute rmf : TaxRuleEffect) :
    isUltraVires statute rmf ↔ ¬ rmfLawful statute rmf := by
  unfold isUltraVires rmfLawful
  constructor
  · intro huv hlaw
    rcases huv with hgt | ⟨hs, hr⟩
    · have hle := hlaw.1
      omega
    · have hr' := hlaw.2 hs
      rw [hr] at hr'
      cases hr'
  · intro hnot
    by_cases hle : rmf.taxPayable ≤ statute.taxPayable
    · right
      cases hs : statute.eligible
      · exfalso
        apply hnot
        refine ⟨hle, ?_⟩
        intro hfalse
        rw [hs] at hfalse
        cases hfalse
      · cases hr : rmf.eligible
        · exact ⟨rfl, rfl⟩
        · exfalso
          apply hnot
          refine ⟨hle, ?_⟩
          intro _
          exact hr
    · left
      omega

/--
  Theorem 5 (within the `rmfLawful` modeling assumption): An RMF rule that reduces or
  maintains tax payable without restricting eligibility satisfies `rmfLawful` under
  this CFF Art. 33 fr. I inc. g) model (abstracting away non-tax-burden separation-of-powers
  or statutory-delegation challenges).
-/
theorem beneficial_rmf_always_lawful (statute rmf : TaxRuleEffect)
    (htax : rmf.taxPayable ≤ statute.taxPayable)
    (helig : rmf.eligible = true) :
    rmfLawful statute rmf := by
  refine ⟨htax, ?_⟩
  intro _
  exact helig

/--
  Theorem 6: Constitutional supremacy (CPEUM Art. 31 fr. IV) blocks any RMF rule
  that imposes a tax burden strictly greater than the federal statute.
-/
theorem constitutional_supremacy_blocks_burden (statute rmf : TaxRuleEffect)
    (hgt : rmf.taxPayable > statute.taxPayable) :
    ¬ rmfLawful statute rmf := by
  intro hlaw
  have hle := hlaw.1
  omega

/--
  Theorem 7: An RMF rule that disqualifies a statutorily eligible taxpayer
  is *ultra vires* regardless of tax rate.
-/
theorem stricter_disqualification_is_ultra_vires (statute rmf : TaxRuleEffect)
    (hs : statute.eligible = true) (hr : rmf.eligible = false) :
    isUltraVires statute rmf := by
  exact Or.inr ⟨hs, hr⟩

/--
  Theorem 8: Under CFF Art. 33 fr. I inc. g), the enforceable tax payable can
  never exceed the federal statutory ceiling nor deny a lawful RMF benefit.
-/
theorem effective_tax_capped_by_statute (statute rmf : TaxRuleEffect) :
    enforceableTax statute rmf ≤ statute.taxPayable ∧
    enforceableTax statute rmf ≤ rmf.taxPayable := by
  unfold enforceableTax
  constructor
  · exact Nat.min_le_left _ _
  · exact Nat.min_le_right _ _

end RmfSatMx
