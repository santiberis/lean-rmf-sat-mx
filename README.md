# lean-rmf-sat-mx

The first **Lean 4** formalization of **Mexico's SAT *Resolución Miscelánea Fiscal* (RMF 2026)** vs. **LISR / LIVA / CFF** statutory hierarchy and constitutional legality (*Principio de Legalidad Tributaria*, **CPEUM Art. 31 fr. IV** & **CFF Art. 33 fr. I inc. g)**).

- **Lean Toolchain:** `leanprover/lean4:v4.36.0`
- **Dependencies:** Zero (no Mathlib, 100% core Lean 4)
- **Proof Integrity:** **30 kernel-verified theorems**, `0 sorry`, `0 native_decide`, `0 warnings`
- **License:** MIT

## Formalization Scope: L0–L4 Ladder & Anti-Slop Guarantee

Evaluated against Michael Bommarito's **L0–L4 legal formalization taxonomy** (`compiling-the-law`), this compendium separates verifiable statutory structure and executable rules from judicial interpretation:

- **L0 (Official Source Provenance):** Verbatim verification against official government gazettes and portals, paired with formal negative controls rejecting regex false positives.
- **L1 (Statutory Graph & Live CI):** Cross-law citation auditing and a live daily DOF Reform Linter watching 321 Mexican federal statutes (`lean-latam-law`).
- **L2 (Typed Thresholds & Comparators):** 11 L0-verified strict-inequality statutory boundary holes (`< k` vs `> k`, omitting `== k`) (`lean-latam-law`).
- **L3 (Executable Statutory Rules & State Machines):** Executable 2026 MX Payroll (`lean-latam-law`), SAT RMF 2026 vs. LISR/CFF normative hierarchy (`lean-rmf-sat-mx`), 6-chapter USMCA/T-MEC trade rules (`lean-usmca`), 35-state OAS constitutional amendment and term-limit state machines (`godel-americas`), and a Paraconsistent + Bitemporal + Defeasible Legal DSL (`lean-lex` — Belnap-Dunn 4-valued `non_explosion`, two-clock `ex tunc`/`ex nunc` + retrospective cures, `lex superior` / `specialis` / `posterior`).
- **L4 (Disputed Facts & Judicial Weight — Explicit Non-Claim):** No compiler settles L4. None of these repositories claim to formalize ambiguous natural-language prose, resolve evidentiary disputes, or replace courts; every theorem proves properties of an explicit, inspectable mathematical specification.

**Zero-Red-Flag Kernel Guarantee:** Core Lean `4.36.0`, zero Mathlib, `0 sorry`, `0 native_decide`, and `0` custom axioms.

### 5-Repo Formal Law Compendium

| Repository | Bommarito Levels | Scope | Status |
| --- | --- | --- | --- |
| [`lean-latam-law`](https://github.com/santiberis/lean-latam-law) | L0, L1, L2, L3 | 340 LATAM statutes (59,013 articles), live daily DOF Reform Linter, 11 L0 boundary holes, 2026 MX Payroll | Public |
| [`godel-americas`](https://github.com/santiberis/godel-americas) | L3 | 35-state OAS constitutional amendment, supermajority quorums & term-limit state machines | Public |
| [`lean-usmca`](https://github.com/santiberis/lean-usmca) | L3 | 6-chapter USMCA / T-MEC trade treaty enforcement engine | Public |
| `lean-rmf-sat-mx` | L3 | SAT RMF 2026 vs. LISR/LIVA/CFF ultra-vires hierarchy, RESICO lumpiness & CSD/CFDI state machines | Companion module (this repo) |
| `lean-lex` | L3 (Meta-Logic) | Paraconsistent (Belnap-Dunn `non_explosion`), bitemporal (`ex tunc`/`ex nunc`), defeasible legal DSL | Companion module |

## Architecture

| Module | Legal Scope | Theorems |
| --- | --- | ---: |
| `RmfSatMx/Hierarchy.lean` | CPEUM Art. 31 fr. IV & CFF Art. 33 fr. I inc. g) Normative Hierarchy (`NormRank`, `rmfLawful`, `isUltraVires`, `enforceableTax`) | 8 |
| `RmfSatMx/ResicoRMF.lean` | RESICO Personas Físicas: LISR Art. 113-E / 113-F vs. RMF Regla 3.13.7 Lumpiness Asymmetry | 9 |
| `RmfSatMx/CSDAndCFDI.lean` | CFF Art. 17-H Bis / 17-H CSD Restriction State Machine + CFDI 4.0 / LIVA Art. 29 fr. IV inc. i) 0% Export Audit Matrix | 13 |
| `RmfSatMx.lean` | Root library entrypoint importing all 3 modules | — |
| `docs/index.html` | Zero-dependency interactive SAT RMF 2026 vs. Statute Conflict & Ultra-Vires Checker | — |

## Key Formalized Results

### 1. Constitutional & Statutory Supremacy (`RmfSatMx/Hierarchy.lean`)
Under **CFF Art. 33 fr. I inc. g)** and **CPEUM Art. 31 fr. IV**, our formal model encodes the tax-burden legality criterion that an SAT *Resolución Miscelánea Fiscal* rule is lawful iff it creates **no greater tax burden** and **no stricter disqualification** than the underlying federal statute (explicit modeling assumption: `beneficial_rmf_always_lawful` and `enforceableTax := min` abstract away non-burden separation-of-powers challenges and assume effective administrative/judicial enforcement of the statutory cap):
```lean
def rmfLawful (statute rmf : TaxRuleEffect) : Prop :=
  rmf.taxPayable ≤ statute.taxPayable ∧ (statute.eligible = true → rmf.eligible = true)
```
Proven theorems include `ultra_vires_iff_exceeds_statute`, `beneficial_rmf_always_lawful`, `constitutional_supremacy_blocks_burden`, `stricter_disqualification_is_ultra_vires`, and `effective_tax_capped_by_statute`.

### 2. RESICO Lumpiness Asymmetry (`RmfSatMx/ResicoRMF.lean`)
- **`steady_earner_rmf_3_13_7_neutral`**: For any constant monthly income `m`, RMF Regla 3.13.7 (definitive monthly payments, no annual return) produces the exact same tax as LISR Art. 113-F annual reconciliation — a pure compliance benefit (`steady_earner_rmf_3_13_7_lawful`).
- **`lumpy_earner_rmf_3_13_7_creates_excess_burden`**: Constructive witness earning `$600,000 MXN` in 1 month and `$0` in 11 months pays **`$15,000 MXN`** (`2.50%`) under RMF Regla 3.13.7 vs. **`$6,600 MXN`** (`1.10%`) under LISR Art. 113-F — an exact **`$8,400 MXN`** difference. Under `LISR Art. 113-F` annual reconciliation, a taxpayer who can file an annual return faces a cash-flow / time-value burden (`saldo a favor` refundable after year-end), whereas mandatory monthly-definitive enforcement without annual reconciliation creates the full `$8,400 MXN` excess burden (`¬ rmfLawful` and `isUltraVires`).

### 3. CSD Restriction State Machine & CFDI 4.0 0% Export Matrix (`RmfSatMx/CSDAndCFDI.lean`)
- **`timely_aclaracion_restores_invoicing_next_day`**: Filing *aclaración* within `≤ 40` business days restores CFDI issuance on the next business day (CFF Art. 17-H Bis párr. 3) pending SAT's 10-day resolution window (`favorable_resolution_restores_active` enforces `days ≤ 10`).
- **`missed_40_day_window_triggers_permanent_cancellation`** & **`cancelled_csd_can_be_reissued_after_cure`**: Exceeding 40 business days without *aclaración* cancels the CSD under CFF Art. 17-H (halting invoicing while cancelled); once the taxpayer cures the underlying irregularity and obtains a new CSD (CFF Art. 17-H párr. 6), invoicing capability is restored (`active`).
- **CFDI 4.0 + LIVA Art. 29 fr. IV inc. i) (exported IT services) & RLIVA Art. 58**: Proves individually that omitting `XEXX010101000`, `ObjetoImp = "02"`, `IVA Tasa 0%`, wire payment from a foreign bank account (`RLIVA Art. 58`), or a valid `Exportacion` attribute (`"01"` No aplica for services per SAT CFDI 4.0 catalog) invalidates 0% export treatment and triggers 16% domestic IVA exposure (`invalid_export_triggers_16_pct_iva`).

## Kernel TCB Audit (`#print axioms`)

Running `lake env lean RmfSatMx/VerifyAxioms.lean` produces the following verbatim Lean 4.36.0 kernel output — **zero `sorryAx`, zero `Lean.ofReduceBool`, zero `Lean.trustCompiler`, zero custom axioms**:

```text
'RmfSatMx.ultra_vires_iff_exceeds_statute' depends on axioms: [propext, Quot.sound]
'RmfSatMx.constitutional_supremacy_blocks_burden' depends on axioms: [propext, Quot.sound]
'RmfSatMx.effective_tax_capped_by_statute' depends on axioms: [propext]
'RmfSatMx.steady_earner_rmf_3_13_7_lawful' depends on axioms: [propext, Quot.sound]
'RmfSatMx.lumpy_earner_rmf_3_13_7_creates_excess_burden' depends on axioms: [propext, Quot.sound]
'RmfSatMx.lumpy_earner_rmf_3_13_7_ultra_vires' depends on axioms: [propext, Quot.sound]
'RmfSatMx.timely_aclaracion_restores_invoicing_next_day' depends on axioms: [propext]
'RmfSatMx.missed_40_day_window_triggers_permanent_cancellation' depends on axioms: [propext]
'RmfSatMx.favorable_resolution_restores_active' depends on axioms: [propext]
'RmfSatMx.cancelled_csd_can_be_reissued_after_cure' depends on axioms: [propext]
'RmfSatMx.invalid_export_triggers_16_pct_iva' does not depend on any axioms
```

## Build & Verify

```bash
lake clean
lake build
lake env lean RmfSatMx/VerifyAxioms.lean
```

## Interactive Verifier

Open `docs/index.html` directly in any browser (zero external dependencies) to run:
1. **RESICO Lumpiness Simulator** (LISR Art. 113-F vs. RMF Regla 3.13.7)
2. **CFF Art. 17-H Bis CSD Restriction Timeline**
3. **CFDI 4.0 + 0% IVA Export Audit Matrix**
