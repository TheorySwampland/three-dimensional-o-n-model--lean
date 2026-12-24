module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! Independent uniform angles in the first quadrant. One coordinate may be
sampled again, and a product which vanishes on two opposite faces has no
boundary term in the integration by parts. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Mark

open Function MeasureTheory Set

variable {V : Type*} [Fintype V]

section Resample

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ] [DecidableEq V]

theorem measurePreserving_update (i : V) :
    MeasurePreserving (fun p : (V → X) × X => update p.1 i p.2)
      ((Measure.pi fun _ : V => μ).prod μ) (Measure.pi fun _ => μ) := by
  have hm : Measurable fun p : (V → X) × X => update p.1 i p.2 := by
    refine measurable_pi_iff.mpr fun j => ?_
    by_cases hj : j = i
    · subst hj
      simpa using measurable_snd
    · simp only [update_of_ne hj]
      exact (measurable_pi_apply j).comp measurable_fst
  refine ⟨hm, (Measure.pi_eq fun s hs => ?_).symm⟩
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  have he : (fun p : (V → X) × X => update p.1 i p.2) ⁻¹' univ.pi s =
      (univ.pi (update s i univ)) ×ˢ s i := by
    ext p
    simp only [mem_preimage, mem_pi, mem_univ, true_implies, mem_prod]
    constructor
    · intro h
      refine ⟨fun j => ?_, by simpa using h i⟩
      by_cases hj : j = i
      · subst hj
        simp
      · simpa [hj] using h j
    · rintro ⟨h1, h2⟩ j
      by_cases hj : j = i
      · subst hj
        simpa using h2
      · simpa [hj] using h1 j
  rw [he, Measure.prod_prod, Measure.pi_pi, ← Finset.prod_erase_mul _ _ (Finset.mem_univ i),
    ← Finset.prod_erase_mul Finset.univ (fun j => μ (s j)) (Finset.mem_univ i), update_self,
    measure_univ, mul_one]
  congr 1
  exact Finset.prod_congr rfl fun j hj => by rw [update_of_ne (Finset.ne_of_mem_erase hj)]

/-- One coordinate may be sampled again. -/
theorem integral_resample (i : V) {f : (V → X) → ℝ} (hf : Integrable f (Measure.pi fun _ => μ)) :
    ∫ t, f t ∂(Measure.pi fun _ => μ) =
      ∫ t, ∫ s, f (update t i s) ∂μ ∂(Measure.pi fun _ => μ) := by
  have h := measurePreserving_update (V := V) μ i
  have h1 := h.integrable_comp_of_integrable hf
  have h2 := integral_map (μ := (Measure.pi fun _ : V => μ).prod μ) h.measurable.aemeasurable
    (f := f) (by rw [h.map_eq]; exact hf.aestronglyMeasurable)
  rw [h.map_eq] at h2
  exact h2.trans (integral_prod _ h1)

end Resample

/-- The uniform law of one angle. -/
def quarter : Measure ℝ := ENNReal.ofReal (2 / Real.pi) • volume.restrict (Icc 0 (Real.pi / 2))

theorem integral_quarter (f : ℝ → ℝ) :
    ∫ t, f t ∂quarter = 2 / Real.pi * ∫ t in (0:ℝ)..Real.pi / 2, f t := by
  rw [quarter, integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul,
    intervalIntegral.integral_of_le (by positivity), integral_Icc_eq_integral_Ioc]

instance : IsProbabilityMeasure quarter where
  measure_univ := by
    rw [quarter, smul_apply, Measure.restrict_apply_univ, Real.volume_Icc, sub_zero,
      smul_eq_mul, ← ENNReal.ofReal_mul (by positivity)]
    have : 2 / Real.pi * (Real.pi / 2) = 1 := by field_simp
    rw [this, ENNReal.ofReal_one]

theorem ae_quarter : ∀ᵐ t ∂quarter, t ∈ Icc 0 (Real.pi / 2) :=
  Measure.ae_smul_measure (ae_restrict_mem measurableSet_Icc) _

/-- The law of the angles at all sites. -/
def angles (V : Type*) [Fintype V] : Measure (V → ℝ) := Measure.pi fun _ => quarter

instance : IsProbabilityMeasure (angles V) := by
  unfold angles
  infer_instance

/-- The closed box of angles. -/
def quadrant (V : Type*) : Set (V → ℝ) := univ.pi fun _ => Icc 0 (Real.pi / 2)

omit [Fintype V] in
theorem isCompact_quadrant : IsCompact (quadrant V) := isCompact_univ_pi fun _ => isCompact_Icc

omit [Fintype V] in
theorem mem_quadrant {t : V → ℝ} : t ∈ quadrant V ↔ ∀ i, t i ∈ Icc 0 (Real.pi / 2) := by
  simp only [quadrant, mem_pi, mem_univ, true_implies]

theorem ae_quadrant : ∀ᵐ t ∂angles V, t ∈ quadrant V := by
  simp only [mem_quadrant]
  exact ae_all_iff.mpr fun i =>
    (measurePreserving_eval (fun _ : V => quarter) i).quasiMeasurePreserving.ae ae_quarter

theorem integrable_angles {f : (V → ℝ) → ℝ} (hf : ContinuousOn f (quadrant V)) :
    Integrable f (angles V) := by
  have h := hf.integrableOn_compact (μ := angles V) isCompact_quadrant
  rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem ae_quadrant] at h

variable [DecidableEq V]

omit [Fintype V] in
theorem update_quadrant {t : V → ℝ} (ht : t ∈ quadrant V) (i : V) {s : ℝ}
    (hs : s ∈ Icc 0 (Real.pi / 2)) : update t i s ∈ quadrant V := by
  refine mem_quadrant.mpr fun j => ?_
  by_cases hj : j = i
  · subst hj
    simpa using hs
  · simpa [hj] using mem_quadrant.mp ht j

/-- A function on the box of angles with continuous coordinate derivatives. The
derivatives need to exist only at inner angles. -/
structure Smooth (F : (V → ℝ) → ℝ) (F' : V → (V → ℝ) → ℝ) : Prop where
  continuous : ContinuousOn F (quadrant V)
  continuous_deriv : ∀ i, ContinuousOn (F' i) (quadrant V)
  deriv : ∀ i, ∀ t ∈ quadrant V, t i ∈ Ioo 0 (Real.pi / 2) →
    HasDerivAt (fun s => F (update t i s)) (F' i t) (t i)

variable {F G : (V → ℝ) → ℝ} {F' G' : V → (V → ℝ) → ℝ}

omit [Fintype V] in
theorem Smooth.mul (hF : Smooth F F') (hG : Smooth G G') :
    Smooth (fun t => F t * G t) (fun i t => F' i t * G t + F t * G' i t) where
  continuous := hF.continuous.mul hG.continuous
  continuous_deriv i := ((hF.continuous_deriv i).mul hG.continuous).add
    (hF.continuous.mul (hG.continuous_deriv i))
  deriv i t ht hi := by
    have h := (hF.deriv i t ht hi).fun_mul (hG.deriv i t ht hi)
    simpa only [update_eq_self] using h

/-- A derivative has zero integral if the function vanishes on both faces. -/
theorem Smooth.integral_deriv (hF : Smooth F F') (i : V) (h0 : ∀ t, t i = 0 → F t = 0)
    (h1 : ∀ t, t i = Real.pi / 2 → F t = 0) : ∫ t, F' i t ∂angles V = 0 := by
  rw [angles, integral_resample quarter i (integrable_angles (hF.continuous_deriv i))]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [ae_quadrant (V := V)] with t ht
  have hu : ContinuousOn (fun s => update t i s) (Icc 0 (Real.pi / 2)) :=
    ((continuous_const (y := t)).update i continuous_id).continuousOn
  have hm : MapsTo (fun s => update t i s) (Icc 0 (Real.pi / 2)) (quadrant V) :=
    fun s hs => update_quadrant ht i hs
  have hp : (0:ℝ) ≤ Real.pi / 2 := by positivity
  have hd (s : ℝ) (hs : s ∈ Ioo 0 (Real.pi / 2)) :
      HasDerivAt (fun s => F (update t i s)) (F' i (update t i s)) s := by
    have h := hF.deriv i (update t i s) (hm (Ioo_subset_Icc_self hs)) (by simpa using hs)
    simpa only [update_idem, update_self] using h
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hp
    (hF.continuous.comp hu hm) hd (((hF.continuous_deriv i).comp hu hm).intervalIntegrable_of_Icc hp)
  rw [integral_quarter, h, comp_apply, comp_apply, h0 _ (update_self i _ t), h1 _ (update_self i _ t)]
  simp

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Mark
end
