module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.RecordLift
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.ReweightMap
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.Signed

/-! A fixed record on a finite spin window. Pulling it back to the torus
changes the extended likelihood by a constant independent of all spins. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal

open MeasureTheory ProbabilityTheory StatisticalMechanics.PhaseDiagram
open Critical.Charge

variable {N : ℕ+} {I : Type} [Fintype I] {F : ℝ → ℝ} {p : ℝ}

def localRecordWeight (w : Fin N) (F : ℝ → ℝ) (ω : I → Sparse.Record) (p : ℝ)
    (η : I → Spin N) : ℝ :=
  Sparse.recordWeight p (fun a => F ((η a).val w)) ω

private theorem spin_coord_mem (w : Fin N) (s : Spin N) : s.val w ∈ Set.Icc (-1 : ℝ) 1 := by
  apply abs_le.mp
  rw [← Real.norm_eq_abs]
  exact (PiLp.norm_apply_le s.val w).trans_eq (norm_eq_of_mem_sphere s)

theorem continuous_localRecordWeight (w : Fin N) (hF : IsRecordResponse F)
    (ω : I → Sparse.Record) (p : ℝ) : Continuous (localRecordWeight w F ω p) := by
  have he (η : I → Spin N) : localRecordWeight w F ω p η =
      recordRate p ω * ∏ a, recordFactor F (ω a) ((η a).val w) :=
    recordWeight_factor F ω p (fun a => (η a).val w)
  rw [funext he]
  refine continuous_const.mul (continuous_finsetProd _ fun a _ => ?_)
  exact (hF.continuous_factor (ω a)).comp_continuous
    ((EuclideanSpace.proj w).continuous.comp (continuous_subtypeVal.comp (continuous_apply a)))
    (fun η => spin_coord_mem w (η a))

theorem localRecordWeight_pos (w : Fin N) (hF : IsRecordResponse F) (ω : I → Sparse.Record)
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) (η : I → Spin N) : 0 < localRecordWeight w F ω p η := by
  rw [localRecordWeight, recordWeight_factor F ω p (fun a => (η a).val w)]
  exact mul_pos (recordRate_pos hp ω)
    (Finset.prod_pos fun a _ => hF.factor_pos (ω a) (spin_coord_mem w (η a)))

variable {T : Type} [Fintype T]

theorem localRecordWeight_extend (w : Fin N) (F : ℝ → ℝ) (ι : I ↪ T)
    (ω : I → Sparse.Record) (p : ℝ) (η : T → Spin N) :
    localRecordWeight w F (extendRecord ι ω) p η =
      (1 - p) ^ (Fintype.card T - Fintype.card I) * localRecordWeight w F ω p (η ∘ ι) :=
  recordWeight_extendRecord ι ω p (fun a => F ((η a).val w))

variable [AddCommGroup T] {β : ℝ} {i j : Fin N} {u v z : Residual i j}

def axisLaw (β : ℝ) (π : Site →+ T) (w w' : Fin N) (k h : T → ℝ) :
    ProbabilityMeasure (T → Spin N) :=
  ⟨(torusLaw N β π).toMeasure.tilted (fun η => axisSum w k η + axisSum w' h η), by
    apply isProbabilityMeasure_tilted
    exact ((continuous_axisSum w k).add (continuous_axisSum w' h)).rexp.integrable_of_hasCompactSupport
      (.of_compactSpace _)⟩

def axisMarginal (β : ℝ) (π : Site →+ T) (w w' : Fin N) (k h : T → ℝ) (ι : I ↪ T) :
    ProbabilityMeasure (I → Spin N) :=
  (axisLaw β π w w' k h).map (fun η => η ∘ ι)

private theorem variance_extendedRecord_le (hij : i ≠ j) (hβ : 0 ≤ β) (π : Site →+ T)
    (huv : u ≠ v) (huz : u ≠ z) (hvz : v ≠ z) (k h : T → ℝ) (hh : ∀ a, 0 ≤ h a)
    (hF : IsRecordResponse F) (ι : I ↪ T) (ω : I → Sparse.Record)
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) (b : I → ℝ) :
    let ρ := (axisLaw β π u.val v.val k h).toMeasure.tilted
      (fun η => Real.log ((1 - p) ^ (Fintype.card T - Fintype.card I) *
        localRecordWeight u.val F ω p (η ∘ ι)))
    variance (axisSum v.val b ∘ (fun η : T → Spin N => η ∘ ι)) ρ ≤
      ∫ η, (axisSum z.val b (η ∘ ι)) ^ 2 ∂ρ := by
  have he := variance_record_le hij hβ π huv huz hvz k h hh hF (extendRecord ι ω) hp
    (extendCoeffs ι b)
  have hs (w : Fin N) : axisSum w (extendCoeffs ι b) =
      axisSum w b ∘ (fun η : T → Spin N => η ∘ ι) :=
    funext (axisSum_extendCoeffs ι b w)
  have hw (η : T → Spin N) :
      Sparse.recordWeight p (fun a => F ((η a).val u.val)) (extendRecord ι ω) =
        (1 - p) ^ (Fintype.card T - Fintype.card I) * localRecordWeight u.val F ω p (η ∘ ι) :=
    localRecordWeight_extend _ _ _ _ _ _
  dsimp only at he
  simp only [hw, hs] at he
  exact he

/-- The posterior on the full torus only uses the observations in the
embedded window. No ambient-size factor remains in its likelihood. -/
theorem variance_localRecord_le (hij : i ≠ j) (hβ : 0 ≤ β) (π : Site →+ T)
    (huv : u ≠ v) (huz : u ≠ z) (hvz : v ≠ z) (k h : T → ℝ) (hh : ∀ a, 0 ≤ h a)
    (hF : IsRecordResponse F) (ι : I ↪ T) (ω : I → Sparse.Record)
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) (b : I → ℝ) :
    let ρ := (axisLaw β π u.val v.val k h).toMeasure.tilted
      (fun η => Real.log (localRecordWeight u.val F ω p (η ∘ ι)))
    variance (axisSum v.val b ∘ (fun η : T → Spin N => η ∘ ι)) ρ ≤
      ∫ η, (axisSum z.val b (η ∘ ι)) ^ 2 ∂ρ := by
  have he := variance_extendedRecord_le hij hβ π huv huz hvz k h hh hF ι ω hp b
  have hc : 0 < (1 - p) ^ (Fintype.card T - Fintype.card I) := pow_pos (sub_pos.mpr hp.2) _
  dsimp only at he
  rw [tilted_log_mul_const _ (fun η : T → Spin N => η ∘ ι)
    (localRecordWeight_pos u.val hF ω hp) hc] at he
  exact he

/-- The same comparison on the marginal. The space, likelihood and
readings in the conclusion stay fixed as the ambient torus varies. -/
theorem variance_marginalRecord_le (hij : i ≠ j) (hβ : 0 ≤ β) (π : Site →+ T)
    (huv : u ≠ v) (huz : u ≠ z) (hvz : v ≠ z) (k h : T → ℝ) (hh : ∀ a, 0 ≤ h a)
    (hF : IsRecordResponse F) (ι : I ↪ T) (ω : I → Sparse.Record)
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) (b : I → ℝ) :
    let ρ := reweight (axisMarginal β π u.val v.val k h ι)
      (continuous_localRecordWeight u.val hF ω p) (localRecordWeight_pos u.val hF ω hp)
    variance (axisSum v.val b) ρ.toMeasure ≤ ∫ η, (axisSum z.val b η) ^ 2 ∂ρ.toMeasure := by
  have hf : Continuous (fun η : T → Spin N => η ∘ ι) :=
    continuous_pi fun a => continuous_apply (ι a)
  have hc : 0 < (1 - p) ^ (Fintype.card T - Fintype.card I) := pow_pos (sub_pos.mpr hp.2) _
  exact variance_le_reweight_map (axisLaw β π u.val v.val k h) hf
    (continuous_localRecordWeight u.val hF ω p) (localRecordWeight_pos u.val hF ω hp)
    (continuous_axisSum v.val b) (continuous_axisSum z.val b) hc
    (variance_extendedRecord_le hij hβ π huv huz hvz k h hh hF ι ω hp b)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal
