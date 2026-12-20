module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.GoldstoneCriterion

/-! For a nonnegative longitudinal covariance, vanishing of normalized
box variances controls every compact probe. The ceiling of the support
radius handles all positive real scales. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase

open Filter MeasureTheory QFTInfra.Foundation
open scoped Topology InnerProductSpace
open QFTModel.ONModel3D.StatisticalMechanics
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

namespace Longitudinal

open Critical (RealTest)
open ProbabilityTheory Spectral
open QFTInfra.LatticeMaximalCorrelation (IsReflectionPositiveState)

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)} {e : Spin N}

theorem integral_fluctuation_sq_le (hr : IsReflectionPositiveState ν.toMeasure)
    (hp : ∀ x y : Site, 0 ≤ covariance (fun σ => ⟪e.val,(σ x).val⟫_ℝ)
      (fun σ => ⟪e.val,(σ y).val⟫_ℝ) ν.toMeasure)
    (f : RealTest) {M : ℝ} (hm : 0 < M)
    (hs : ∀ y ∈ tsupport (⇑f), ‖y‖ ≤ M) (R : Scale) (hR : 1 ≤ R.val) :
    (∫ σ, (fluctuation (magnetization ν) R σ (directionTest e.val f))^2 ∂ν.toMeasure) ≤
      (SchwartzMap.seminorm ℝ 0 0 f)^2 * (M+1)^5 *
        windowCov ν.toMeasure ⌈M * R.val⌉₊ (readSpin e) (readSpin e) := by
  let r := ⌈M * R.val⌉₊
  let C := SchwartzMap.seminorm ℝ 0 0 f
  have hC : 0 ≤ C := apply_nonneg _ _
  have hM := mul_pos hm R.property
  have hr₀ : 0 < (r : ℝ) := hM.trans_le (Nat.le_ceil _)
  have hr₁ : (r : ℝ) ≤ (M+1) * R.val := by
    have hc := Nat.ceil_lt_add_one hM.le
    unfold r
    linarith only [hc,hR]
  have hc (x y : Site) : 0 ≤ corr ν (probe ν e.val) (y-x) := by
    rw [corr_probe_eq_covariance hr.stationary]
    exact hp _ _
  let S := ∑ x ∈ box r, ∑ y ∈ box r, corr ν (probe ν e.val) (y-x)
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hc _ _
  rw [integral_fluctuation_sq_box hr.stationary e f hs,windowCov_readSpin hr]
  calc
    _ ≤ C^2 * S / R.val^5 := by
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      unfold S
      simp only [Finset.mul_sum]
      refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ =>
        mul_le_mul_of_nonneg_right ?_ (hc x y)
      refine (le_abs_self _).trans ?_
      rw [abs_mul,← Real.norm_eq_abs,← Real.norm_eq_abs,sq]
      exact mul_le_mul (SchwartzMap.norm_le_seminorm ℝ _ _)
        (SchwartzMap.norm_le_seminorm ℝ _ _) (norm_nonneg _) hC
    _ ≤ C^2 * (M+1)^5 * (S / (r : ℝ)^5) := by
      rw [← mul_div_assoc,div_le_div_iff₀ (pow_pos R.property _) (by positivity)]
      have he := pow_le_pow_left₀ (Nat.cast_nonneg r) hr₁ 5
      rw [mul_pow] at he
      refine (mul_le_mul_of_nonneg_left he (mul_nonneg (sq_nonneg C) hS)).trans_eq ?_
      ring

theorem tendsto_fluctuation_sq_of_box (hr : IsReflectionPositiveState ν.toMeasure)
    (hp : ∀ x y : Site, 0 ≤ covariance (fun σ => ⟪e.val,(σ x).val⟫_ℝ)
      (fun σ => ⟪e.val,(σ y).val⟫_ℝ) ν.toMeasure)
    (hz : ZeroCross ν.toMeasure (readSpin e) (readSpin e)) (f : RealTest)
    (hf : HasCompactSupport (⇑f)) :
    Tendsto (fun R : Scale =>
      ∫ σ, (fluctuation (magnetization ν) R σ (directionTest e.val f))^2 ∂ν.toMeasure)
        atTop (𝓝 0) := by
  obtain ⟨M,hM,H⟩ := hf.isCompact.isBounded.exists_pos_norm_le
  have ht : Tendsto (fun R : Scale => R.val) atTop atTop :=
    tendsto_Ioi_atTop.mp tendsto_id
  have hs : Tendsto (fun R : Scale => ⌈M * R.val⌉₊) atTop atTop :=
    tendsto_nat_ceil_atTop.comp (ht.const_mul_atTop hM)
  have hu := (hz.comp hs).const_mul ((SchwartzMap.seminorm ℝ 0 0 f)^2 * (M+1)^5)
  rw [mul_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (Eventually.of_forall fun _ => integral_nonneg fun _ => sq_nonneg _) ?_
  exact (ht.eventually (eventually_ge_atTop 1)).mono fun R hR =>
    integral_fluctuation_sq_le hr hp f hM H R hR

theorem longitudinalZero_of_box (hr : IsReflectionPositiveState ν.toMeasure)
    (hp : ∀ x y : Site, 0 ≤ covariance (fun σ => ⟪e.val,(σ x).val⟫_ℝ)
      (fun σ => ⟪e.val,(σ y).val⟫_ℝ) ν.toMeasure)
    (hz : ZeroCross ν.toMeasure (readSpin e) (readSpin e)) :
    LongitudinalZero ν e :=
  tendsto_fluctuation_sq_of_box hr hp hz _
    (hasCompactSupport_negativeLaplace Critical.plateauBump.hasCompactSupport)

end Longitudinal

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase
end
