module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.Block
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.Linear

/-! Domination of a box covariance. A pointwise comparison away from the
diagonal costs one fixed correction per site by translation invariance. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal

open Filter MeasureTheory ProbabilityTheory
open StatisticalMechanics (shift)
open QFTInfra.LatticeMaximalCorrelation
  (IsLocalL2 IsReflectionPositiveState cov_shift mem_shift)
open scoped Topology

variable {N : ℕ+} {μ : Measure (SpinConfiguration N)} [IsFiniteMeasure μ]
  {U U' V : SpinConfiguration N → ℝ} {r r' s : ℕ} {C : ℝ}

theorem windowCov_eq_of_memLp (hr : IsReflectionPositiveState μ)
    (hU : MemLp U 2 μ) (hV : MemLp V 2 μ) (R : ℕ) :
    windowCov μ R U V =
      (∑ x ∈ box R, ∑ y ∈ box R, covariance (U ∘ shift x) (V ∘ shift y) μ) / (R : ℝ) ^ 5 := by
  unfold windowCov windowSum
  rw [covariance_sum_sum' (X := fun x => U ∘ shift x) (Y := fun y => V ∘ shift y)
    (fun x _ => mem_shift hr x hU) (fun y _ => mem_shift hr y hV)]

theorem tendsto_box_diagonal (D : ℝ) :
    Tendsto (fun R : ℕ => ((box R).card : ℝ) * D / (R : ℝ) ^ 5) atTop (𝓝 0) := by
  have ht : Tendsto (fun R : ℕ => 1 / (R : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have h := ((((ht.const_add 2).pow 3).mul (ht.pow 2)).mul_const D)
  rw [zero_pow (by decide : 2 ≠ 0), mul_zero, zero_mul] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with R hR
  rw [StatisticalMechanics.PhaseDiagram.Pressure.box_card]
  push_cast
  have hR' : 0 < (R : ℝ) := by exact_mod_cast hR
  field_simp

/-- Keep the signed diagonal correction even when the reference covariance
at the origin is negative. -/
theorem windowCov_domination_offDiagonal (hr : IsReflectionPositiveState μ)
    (hU : MemLp U 2 μ) (hU' : MemLp U' 2 μ) (hV : MemLp V 2 μ)
    (hdom : ∀ x y : Site, x ≠ y → |covariance (U' ∘ shift x) (V ∘ shift y) μ| ≤
      C * covariance (U ∘ shift x) (V ∘ shift y) μ) (R : ℕ) :
    |windowCov μ R U' V| ≤ C * windowCov μ R U V +
      ((box R).card : ℝ) * (|covariance U' V μ| - C * covariance U V μ) / (R : ℝ) ^ 5 := by
  let D := |covariance U' V μ| - C * covariance U V μ
  have hall (x y : Site) :
      |covariance (U' ∘ shift x) (V ∘ shift y) μ| ≤
        C * covariance (U ∘ shift x) (V ∘ shift y) μ + (if x = y then D else 0) := by
    by_cases h : x = y
    · subst y
      have hu : covariance (U ∘ shift x) (V ∘ shift x) μ = covariance U V μ :=
        cov_shift hr x hU hV
      have hu' : covariance (U' ∘ shift x) (V ∘ shift x) μ = covariance U' V μ :=
        cov_shift hr x hU' hV
      rw [hu, hu', ite_eq_left rfl]
      unfold D
      rw [add_sub_cancel]
    · rw [ite_eq_right h, add_zero]
      exact hdom x y h
  rw [windowCov_eq_of_memLp hr hU' hV, windowCov_eq_of_memLp hr hU hV,
    abs_div, abs_of_nonneg (by positivity : 0 ≤ (R : ℝ) ^ 5), ← mul_div_assoc, ← add_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ x ∈ box R, ((∑ y ∈ box R, C * covariance (U ∘ shift x) (V ∘ shift y) μ) + D) := by
      refine Finset.sum_le_sum fun x hx => (Finset.abs_sum_le_sum_abs _ _).trans ?_
      simpa only [Finset.sum_add_distrib, Finset.sum_ite_eq, ite_eq_left hx] using
        (Finset.sum_le_sum (s := box R) fun y _ => hall x y)
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      simp only [D, Finset.mul_sum]

theorem ZeroCross.of_domination_offDiagonal (hz : ZeroCross μ U V)
    (hr : IsReflectionPositiveState μ) (hU : MemLp U 2 μ) (hU' : MemLp U' 2 μ)
    (hV : MemLp V 2 μ)
    (hdom : ∀ x y : Site, x ≠ y → |covariance (U' ∘ shift x) (V ∘ shift y) μ| ≤
      C * covariance (U ∘ shift x) (V ∘ shift y) μ) : ZeroCross μ U' V := by
  unfold ZeroCross at hz ⊢
  have ht := (hz.const_mul C).add (tendsto_box_diagonal (|covariance U' V μ| - C * covariance U V μ))
  rw [mul_zero, add_zero] at ht
  refine squeeze_zero_norm' (Eventually.of_forall fun R => ?_) ht
  rw [Real.norm_eq_abs]
  exact windowCov_domination_offDiagonal hr hU hU' hV hdom R

theorem zeroCross_of_domination_offDiagonal (hr : IsReflectionPositiveState μ)
    (hU : IsLocalL2 μ (Metric.closedBall 0 r) U) (hU' : IsLocalL2 μ (Metric.closedBall 0 r') U')
    (hV : IsLocalL2 μ (Metric.closedBall 0 s) V)
    (hdom : ∀ x y : Site, x ≠ y → |covariance (U' ∘ shift x) (V ∘ shift y) μ| ≤
      C * covariance (U ∘ shift x) (V ∘ shift y) μ) (hz : ZeroCross μ U V) :
    ZeroCross μ U' V :=
  hz.of_domination_offDiagonal hr hU.memLp hU'.memLp hV.memLp hdom

theorem zeroCross_of_domination (hr : IsReflectionPositiveState μ)
    (hU : IsLocalL2 μ (Metric.closedBall 0 r) U) (hU' : IsLocalL2 μ (Metric.closedBall 0 r') U')
    (hV : IsLocalL2 μ (Metric.closedBall 0 s) V)
    (hdom : ∀ x y : Site, |covariance (U' ∘ shift x) (V ∘ shift y) μ| ≤
      C * covariance (U ∘ shift x) (V ∘ shift y) μ) (hz : ZeroCross μ U V) :
    ZeroCross μ U' V :=
  zeroCross_of_domination_offDiagonal hr hU hU' hV (fun x y _ => hdom x y) hz

/-- A finite weighted family of comparison observables need not share a
common localization radius. -/
theorem zeroCross_of_domination_sum {ι : Type*} (hr : IsReflectionPositiveState μ)
    (hU' : IsLocalL2 μ (Metric.closedBall 0 r') U') (hV : IsLocalL2 μ (Metric.closedBall 0 s) V)
    (E : Finset ι) (d : ι → ℝ) (F : ι → SpinConfiguration N → ℝ)
    (hF : ∀ i ∈ E, MemLp (F i) 2 μ)
    (hdom : ∀ x y : Site, |covariance (U' ∘ shift x) (V ∘ shift y) μ| ≤
      C * ∑ i ∈ E, d i * covariance (F i ∘ shift x) (V ∘ shift y) μ)
    (hz : ∀ i ∈ E, ZeroCross μ (F i) V) : ZeroCross μ U' V := by
  let G (i : ι) := d i • F i
  have hg (i : ι) (hi : i ∈ E) : MemLp (G i) 2 μ := (hF i hi).const_smul _
  have hsum := ZeroCross.sum hr E G hg hV.memLp (fun i hi => (hz i hi).smul (d i))
  refine hsum.of_domination_offDiagonal hr (memLp_finsetSum' E hg) hU'.memLp hV.memLp
    (C := C) fun x y _ => ?_
  have he : (∑ i ∈ E, G i) ∘ shift x = ∑ i ∈ E, d i • (F i ∘ shift x) := by
    funext σ
    simp only [G, Function.comp_apply, Finset.sum_apply, Pi.smul_apply]
  rw [he, covariance_sum_left' (X := fun i => d i • (F i ∘ shift x)) (Y := V ∘ shift y)
    (fun i hi => (mem_shift hr x (hF i hi)).const_smul (d i)) (mem_shift hr y hV.memLp)]
  simpa only [covariance_smul_left] using hdom x y

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal
