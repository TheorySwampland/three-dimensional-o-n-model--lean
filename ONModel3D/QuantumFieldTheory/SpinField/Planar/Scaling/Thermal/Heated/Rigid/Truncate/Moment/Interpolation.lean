module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.Moment.Scalar

/-! An absolute first moment estimate for a bounded linear transformation also controls all its higher moments. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.Moment

open Critical Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress Stress.Fixed Stress.Fixed.Construction Detect
open Detect (gibbsAverage freeCube prediction)

variable {X : Observable} {p r : ℕ} {C A : ℝ}

/-- Truncation at a variable height. -/
def clip (t x : ℝ) := max (-t) (min t x)

theorem clip_continuous (t : ℝ) : Continuous (clip t) := by
  unfold clip
  fun_prop

theorem abs_clip {t : ℝ} (ht : 0 ≤ t) (x : ℝ) : |clip t x| ≤ t :=
  abs_le.mpr ⟨le_max_left _ _,max_le (by linarith) (min_le_left _ _)⟩

theorem clip_error {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    |x - clip t x| = max (|x| - t) 0 := by
  by_cases h : |x| ≤ t
  · obtain ⟨h₁,h₂⟩ := abs_le.mp h
    rw [clip,min_eq_right h₂,max_eq_right h₁,sub_self,abs_zero,max_eq_right (sub_nonpos.mpr h)]
  have h' := not_le.mp h
  rw [max_eq_left (sub_nonneg.mpr h'.le)]
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx] at h' ⊢
    rw [clip,min_eq_left h'.le,max_eq_right (by linarith),abs_of_nonneg (by linarith)]
  rw [abs_of_nonpos hx] at h' ⊢
  rw [clip,min_eq_right (by linarith),max_eq_left (by linarith),abs_of_nonpos (by linarith)]
  ring

/-- Only functions of the same box enter both endpoint bounds. -/
theorem operator (hp : 2 ≤ p) (μ ν : ProbabilityMeasure (SpinConfiguration 2))
    (T : Observable → Observable) (hC : 1 ≤ C)
    (hc : ∀ F, Continuous F → Continuous (T F))
    (hs : ∀ F G, Continuous F → Continuous G → T (F-G) = T F - T G)
    (hb : ∀ F, Continuous F → ∀ t : ℝ, 0 ≤ t → (∀ σ, |F σ| ≤ t) → ∀ σ, |T F σ| ≤ C*t)
    (ho : ∀ F, Continuous F → DependsOn F (box r : Set Site) →
      (∫ σ, |T F σ| ∂ν.toMeasure) ≤ A * ∫ σ, |F σ| ∂μ.toMeasure)
    (hX : Continuous X) (hd : DependsOn X (box r : Set Site)) :
    (∫ σ, |T X σ|^p ∂ν.toMeasure) ≤ (C^p*A) * ∫ σ, |X σ|^p ∂μ.toMeasure := by
  have hC₀ : 0 < C := zero_lt_one.trans_le hC
  let Y : Observable := fun σ => T X σ / C
  have hY : Continuous Y := (hc _ hX).div_const _
  have h₁ (t : ℝ) (ht : 0 ≤ t) :
      (∫ σ, max (|Y σ|-t) 0 ∂ν.toMeasure) ≤ A * ∫ σ, max (|X σ|-t) 0 ∂μ.toMeasure := by
    let Z : Observable := fun σ => clip t (X σ)
    have hZ : Continuous Z := (clip_continuous _).comp hX
    have hz := hb _ hZ t ht fun _ => abs_clip ht _
    have hR : Continuous (X-Z) := hX.sub hZ
    have hr : DependsOn (X-Z) (box r : Set Site) := fun σ τ h =>
      congrArg (fun x => x - clip t x) (hd h)
    have hh := ho _ hR hr
    simp only [Pi.sub_apply, Z, clip_error ht] at hh
    refine le_trans ?_ hh
    refine integral_mono
      ((IsBoundedObservable.of_continuous
        ((hY.abs.sub continuous_const).max continuous_const)).integrable ν)
      ((IsBoundedObservable.of_continuous (hc _ hR).abs).integrable ν) fun σ => ?_
    rw [hs _ _ hX hZ,Pi.sub_apply]
    refine max_le (sub_le_iff_le_add.mpr ?_) (abs_nonneg _)
    rw [show Y σ = T X σ / C from rfl,abs_div,abs_of_pos hC₀,div_le_iff₀ hC₀]
    have hu := mul_le_mul_of_nonneg_left hC (abs_nonneg (T X σ - T Z σ))
    have hv := abs_add_le (T X σ - T Z σ) (T Z σ)
    rw [sub_add_cancel] at hv
    linarith only [hu,hz σ,hv]
  have h₂ := interpolate hp μ ν hX hY h₁
  simp only [Y,abs_div,abs_of_pos hC₀,div_pow,integral_div] at h₂
  exact ((div_le_iff₀ (by positivity : 0 < C^p)).mp h₂).trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.Moment
end
