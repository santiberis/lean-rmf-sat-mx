/-
  RmfSatMx/CSDAndCFDI.lean

  Formalization of:
  1. CFF Art. 17-H Bis & Art. 17-H — *Certificado de Sello Digital (CSD)*
     Temporary Restriction & Reissue State Machine:
     - Temporary restriction halts CFDI issuance.
     - Filing *aclaración* within ≤ 40 business days restores invoicing on the
       next business day (CFF Art. 17-H Bis párr. 3) pending SAT's 10-day
       resolution (párr. 4).
     - Missing the 40-business-day window triggers CSD cancellation under
       CFF Art. 17-H; once the taxpayer cures the underlying irregularity and
       obtains a new CSD (CFF Art. 17-H párr. 6), invoicing is restored.
  2. CFDI 4.0 + LIVA Art. 29 fr. IV inc. i) (exported IT services) & RLIVA Art. 58
     — 0% IVA Service Export Audit Matrix:
     - Generic foreign RFC (`XEXX010101000`), `ObjetoImp = "02"`, `IVA Tasa 0%`,
       wire paid from foreign bank account (`RLIVA Art. 58`), and valid
       `Exportacion` attribute (`"01"` No aplica for services per SAT CFDI 4.0 catalog).
     - Proves every missing field invalidates 0% export treatment and exposes
       the invoice to 16% domestic IVA.

  100% core Lean 4.36.0 (zero Mathlib, zero sorry, zero native_decide).
-/

namespace RmfSatMx

/-! ### Part 1: CFF Art. 17-H Bis CSD Restriction State Machine -/

/-- Statutory 40-business-day *aclaración* deadline (CFF Art. 17-H Bis párr. 2). -/
def csdAclaracionDeadlineDays : Nat := 40

/-- Statutory 10-business-day SAT resolution window (CFF Art. 17-H Bis párr. 4). -/
def csdSatResolutionDeadlineDays : Nat := 10

/-- Whether SAT issued its *aclaración* ruling within the 10-business-day statutory target.
    Under CFF Art. 17-H Bis, a late SAT ruling (`days > 10`) is NOT voided and still
    transitions the CSD state. -/
def isTimelySatResolution (days : Nat) : Bool :=
  days ≤ csdSatResolutionDeadlineDays

/-- Lifecycle status of a taxpayer's *Certificado de Sello Digital (CSD)*. -/
inductive CSDStatus where
  | active
  | temporarilyRestricted
  | restoredPendingResolution
  | permanentlyCancelled
  deriving DecidableEq, Repr

/-- Events driving the CFF Art. 17-H Bis / Art. 17-H CSD state machine. -/
inductive CSDAction where
  | satRestricts
  | taxpayerFilesAclaracion (businessDay : Nat)
  | deadlineExpires (businessDaysElapsed : Nat)
  | satResolves (favorable : Bool) (resolutionDays : Nat)
  | taxpayerCuresAndReissuesCSD (irregularityCured : Bool)
  deriving DecidableEq, Repr

/-- Whether the taxpayer is legally able to stamp/issue CFDI invoices. -/
def canIssueCFDI : CSDStatus → Bool
  | .active                    => true
  | .temporarilyRestricted     => false
  | .restoredPendingResolution => true
  | .permanentlyCancelled      => false

/-- Deterministic transition function for CFF Art. 17-H Bis & Art. 17-H. -/
def stepCSD (s : CSDStatus) (a : CSDAction) : CSDStatus :=
  match s, a with
  | .permanentlyCancelled, .taxpayerCuresAndReissuesCSD cured =>
      if cured then .active else .permanentlyCancelled
  | .permanentlyCancelled, _ => .permanentlyCancelled
  | .active, .satRestricts => .temporarilyRestricted
  | .temporarilyRestricted, .taxpayerFilesAclaracion d =>
      if d ≤ csdAclaracionDeadlineDays then .restoredPendingResolution
      else .permanentlyCancelled
  | .temporarilyRestricted, .deadlineExpires d =>
      if d > csdAclaracionDeadlineDays then .permanentlyCancelled
      else .temporarilyRestricted
  | .restoredPendingResolution, .satResolves favorable _ =>
      if favorable then .active else .permanentlyCancelled
  | status, _ => status

/-- Theorem 18: Temporary restriction under CFF Art. 17-H Bis immediately halts CFDI issuance. -/
theorem restriction_halts_invoicing :
    canIssueCFDI (stepCSD .active .satRestricts) = false := by
  rfl

/--
  Theorem 19: CFF Art. 17-H Bis párr. 3 next-business-day restoration rule.
  Filing *aclaración* within the 40-business-day statutory window restores CSD
  invoicing capability pending SAT's resolution.
-/
theorem timely_aclaracion_restores_invoicing_next_day (d : Nat) (h : d ≤ 40) :
    stepCSD .temporarilyRestricted (.taxpayerFilesAclaracion d) = .restoredPendingResolution ∧
    canIssueCFDI (stepCSD .temporarilyRestricted (.taxpayerFilesAclaracion d)) = true := by
  simp [stepCSD, csdAclaracionDeadlineDays, h, canIssueCFDI]

/--
  Theorem 20: Missing the 40-business-day *aclaración* window triggers permanent
  CSD cancellation under CFF Art. 17-H and blocks invoicing.
-/
theorem missed_40_day_window_triggers_permanent_cancellation (d : Nat) (h : d > 40) :
    stepCSD .temporarilyRestricted (.deadlineExpires d) = .permanentlyCancelled ∧
    canIssueCFDI (stepCSD .temporarilyRestricted (.deadlineExpires d)) = false := by
  have hlt : 40 < d := h
  simp [stepCSD, csdAclaracionDeadlineDays, hlt, canIssueCFDI]

/-- Theorem 21: A favorable SAT resolution (timely within 10 business days or late)
    restores full active status under CFF Art. 17-H Bis párr. 4. -/
theorem favorable_resolution_restores_active (days : Nat) (_h : days ≤ 10) :
    stepCSD .restoredPendingResolution (.satResolves true days) = .active := rfl

/-- Theorem 22: An unfavorable SAT resolution (timely within 10 business days or late)
    cancels the CSD under CFF Art. 17-H. -/
theorem unfavorable_resolution_cancels_csd (days : Nat) (_h : days ≤ 10) :
    stepCSD .restoredPendingResolution (.satResolves false days) = .permanentlyCancelled := rfl

/-- Late SAT rulings (`days > 10`) still transition CSD state rather than leaving the CSD
    stuck in `restoredPendingResolution` (CFF Art. 17-H Bis does not void late rulings). -/
theorem late_sat_resolution_still_transitions (days : Nat) :
    stepCSD .restoredPendingResolution (.satResolves true days) = .active ∧
    stepCSD .restoredPendingResolution (.satResolves false days) = .permanentlyCancelled ∧
    canIssueCFDI (stepCSD .restoredPendingResolution (.satResolves false days)) = false :=
  ⟨rfl, rfl, rfl⟩

/-- Concrete witness at business day 11 (`days > 10`): late denial cancels CSD and halts CFDI;
    late approval restores full `.active` status. -/
theorem late_sat_ruling_day_11_transitions :
    stepCSD .restoredPendingResolution (.satResolves false 11) = .permanentlyCancelled ∧
    stepCSD .restoredPendingResolution (.satResolves true 11) = .active ∧
    isTimelySatResolution 11 = false := by
  decide

/--
  Theorem 23: Under CFF Art. 17-H (sixth paragraph), a cancelled CSD halts invoicing
  while cancelled, and once the taxpayer cures the underlying irregularity and obtains
  a new CSD, invoicing capability is restored (`active`).
-/
theorem cancelled_csd_can_be_reissued_after_cure :
    canIssueCFDI .permanentlyCancelled = false ∧
    stepCSD .permanentlyCancelled (.taxpayerCuresAndReissuesCSD true) = .active ∧
    canIssueCFDI (stepCSD .permanentlyCancelled (.taxpayerCuresAndReissuesCSD true)) = true := by
  exact ⟨rfl, rfl, rfl⟩

/-! ### Part 2: CFDI 4.0 + LIVA Art. 29 fr. IV inc. i) & RLIVA Art. 58 IT Service Export Audit Matrix -/

/--
  Audit checklist for a Mexican IT service-export CFDI 4.0 claiming 0% IVA under
  LIVA Art. 29 fr. IV inc. i) (exported IT services), RLIVA Art. 58 (foreign-bank wire),
  and RMF 2026 CFDI 4.0 Anexo 20 rules (`Exportacion = "01"` No aplica for services).
-/
structure CFDIExportInvoice where
  hasGenericForeignRFC     : Bool -- Receptor RFC = XEXX010101000
  hasObjetoImp02           : Bool -- Concepto ObjetoImp = "02" (Sí objeto de impuesto)
  hasTasaCero              : Bool -- Traslado IVA TipoFactor=Tasa, TasaOCuota=0.000000
  hasForeignWireFromAbroad : Bool -- Payment wired from foreign bank account (RLIVA Art. 58)
  hasValidExportacionAttr  : Bool -- CFDI 4.0 Exportacion = "01" (No aplica) for IT services per SAT catalog
  deriving DecidableEq, Repr

/-- Decidable check for 0% IVA export compliance. -/
def isZeroRateExportCompliant (inv : CFDIExportInvoice) : Bool :=
  inv.hasGenericForeignRFC &&
  inv.hasObjetoImp02 &&
  inv.hasTasaCero &&
  inv.hasForeignWireFromAbroad &&
  inv.hasValidExportacionAttr

/-- Propositional specification of 0% IVA export qualification. -/
def qualifiesZeroRateExport (inv : CFDIExportInvoice) : Prop :=
  isZeroRateExportCompliant inv = true

/-- Effective IVA rate exposure in percent: 0% if fully compliant, 16% domestic IVA otherwise. -/
def effectiveIVARatePct (inv : CFDIExportInvoice) : Nat :=
  if isZeroRateExportCompliant inv then 0 else 16

/-- Theorem 24: A fully compliant CFDI 4.0 export invoice qualifies for 0% IVA. -/
theorem complete_cfdi_export_qualifies_zero_rate :
    qualifiesZeroRateExport ⟨true, true, true, true, true⟩ ∧
    effectiveIVARatePct ⟨true, true, true, true, true⟩ = 0 := by
  exact ⟨rfl, rfl⟩

/-- Theorem 25: Missing generic foreign RFC (`XEXX010101000`) invalidates 0% export treatment. -/
theorem missing_xexx_rfc_invalidates_zero_rate (inv : CFDIExportInvoice)
    (h : inv.hasGenericForeignRFC = false) :
    ¬ qualifiesZeroRateExport inv := by
  unfold qualifiesZeroRateExport isZeroRateExportCompliant
  simp [h]

/-- Theorem 26: Missing `ObjetoImp = "02"` invalidates 0% export treatment. -/
theorem missing_objeto_imp_02_invalidates_zero_rate (inv : CFDIExportInvoice)
    (h : inv.hasObjetoImp02 = false) :
    ¬ qualifiesZeroRateExport inv := by
  unfold qualifiesZeroRateExport isZeroRateExportCompliant
  simp [h]

/-- Theorem 27: Missing `IVA Tasa 0%` traslado node invalidates 0% export treatment. -/
theorem missing_tasa_cero_invalidates_zero_rate (inv : CFDIExportInvoice)
    (h : inv.hasTasaCero = false) :
    ¬ qualifiesZeroRateExport inv := by
  unfold qualifiesZeroRateExport isZeroRateExportCompliant
  simp [h]

/-- Theorem 28: Missing wire payment from a foreign bank account invalidates 0% export treatment. -/
theorem missing_foreign_wire_invalidates_zero_rate (inv : CFDIExportInvoice)
    (h : inv.hasForeignWireFromAbroad = false) :
    ¬ qualifiesZeroRateExport inv := by
  unfold qualifiesZeroRateExport isZeroRateExportCompliant
  simp [h]

/-- Theorem 29: Missing valid CFDI 4.0 `Exportacion` attribute invalidates 0% export treatment. -/
theorem missing_exportacion_attr_invalidates_zero_rate (inv : CFDIExportInvoice)
    (h : inv.hasValidExportacionAttr = false) :
    ¬ qualifiesZeroRateExport inv := by
  unfold qualifiesZeroRateExport isZeroRateExportCompliant
  simp [h]

/-- Theorem 30: Any non-compliant export invoice defaults to 16% domestic IVA exposure. -/
theorem invalid_export_triggers_16_pct_iva (inv : CFDIExportInvoice)
    (h : ¬ qualifiesZeroRateExport inv) :
    effectiveIVARatePct inv = 16 := by
  unfold qualifiesZeroRateExport at h
  unfold effectiveIVARatePct
  cases hc : isZeroRateExportCompliant inv
  · rfl
  · exfalso
    exact h hc

end RmfSatMx
