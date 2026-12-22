module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Plane
import ONModel3D.StatisticalMechanics.PhaseDiagram.Infrared.Variation

/-! The rotation identity preceding (2) in os/cluster.md. Each label has
its own real weight. Differentiating the product removes exactly one
label, even if several weights coincide or have overlapping support. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Pairing

open Critical MeasureTheory Filter
open StatisticalMechanics.PhaseDiagram.Infrared (hasDerivAt_integral_compact)

/-- Rotate the transverse reading at the marked label together with all
longitudinal readings. The derivative of the invariant integral is zero. -/
theorem ward_product {ι : Type} [DecidableEq ι] {ν : ProbabilityMeasure (SpinConfiguration 2)}
    (hs : IsSpinSymmetric ν) (S : Finset Site) (c : ι → Site → ℝ) (s : Finset ι) (i : ι) :
    (∫ σ, weightedSpin S (c i) σ 0 * ∏ j ∈ s, weightedSpin S (c j) σ 0 ∂ν.toMeasure) =
      ∑ j ∈ s, ∫ σ, (∏ k ∈ s.erase j, weightedSpin S (c k) σ 0) *
        (weightedSpin S (c i) σ 1 * weightedSpin S (c j) σ 1) ∂ν.toMeasure := by
  let X (k : ι) (σ : SpinConfiguration 2) := weightedSpin S (c k) σ 0
  let Y (k : ι) (σ : SpinConfiguration 2) := weightedSpin S (c k) σ 1
  have hx (k) : Continuous (X k) := continuous_weightedSpin_apply 2 S (c k) 0
  have hy (k) : Continuous (Y k) := continuous_weightedSpin_apply 2 S (c k) 1
  let A k (t : ℝ) σ := Real.cos t * X k σ + Real.sin t * Y k σ
  let B k (t : ℝ) σ := Real.cos t * Y k σ - Real.sin t * X k σ
  let H t σ := B i t σ * ∏ k ∈ s, A k t σ
  let D t σ := (∑ j ∈ s, (∏ k ∈ s.erase j, A k t σ) * (B i t σ * B j t σ)) -
    A i t σ * ∏ k ∈ s, A k t σ
  have hd (t : ℝ) (σ) : HasDerivAt (fun r => H r σ) (D t σ) t := by
    have ha (k) : HasDerivAt (fun r => A k r σ) (B k t σ) t := by
      refine (((Real.hasDerivAt_cos t).mul_const (X k σ)).add
        ((Real.hasDerivAt_sin t).mul_const (Y k σ))).congr_deriv ?_
      unfold B
      ring
    have hb : HasDerivAt (fun r => B i r σ) (-A i t σ) t := by
      refine (((Real.hasDerivAt_cos t).mul_const (Y i σ)).sub
        ((Real.hasDerivAt_sin t).mul_const (X i σ))).congr_deriv ?_
      unfold A
      ring
    have hp := HasDerivAt.fun_finsetProd (u := s)
      (f := fun k r => A k r σ) (f' := fun k => B k t σ) (fun k _ => ha k)
    refine (hb.mul hp).congr_deriv ?_
    rw [neg_mul, neg_add_eq_sub, Finset.mul_sum]
    exact congrArg (· - A i t σ * ∏ k ∈ s, A k t σ)
      (Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _)
  have hH (t) : Continuous (H t) := by
    unfold H A B
    fun_prop
  have hD : Continuous (Function.uncurry D) := by
    unfold Function.uncurry D A B
    fun_prop
  have hc (t : ℝ) : (∫ σ, H t σ ∂ν.toMeasure) =
      ∫ σ, Y i σ * ∏ k ∈ s, X k σ ∂ν.toMeasure := by
    have h : Continuous fun σ => Y i σ * ∏ k ∈ s, X k σ :=
      (hy i).mul (continuous_finsetProd s fun k _ => hx k)
    have h01 : (0 : Fin (2 : ℕ+)) ≠ 1 := by decide
    simpa only [H, A, B, X, Y, weightedSpin_rotate, planeRotation_first h01,
      planeRotation_second h01] using hs.integral_rotate (planeRotation h01 t) h
  have ht := hasDerivAt_integral_compact (μ := ν.toMeasure) H D hH hD hd 0
  have hz := ht.unique ((hasDerivAt_const _ _).congr_of_eventuallyEq (Eventually.of_forall hc))
  have hi (j) :
      Integrable (fun σ => (∏ k ∈ s.erase j, X k σ) * (Y i σ * Y j σ)) ν.toMeasure :=
    ((continuous_finsetProd (s.erase j) fun k _ => hx k).mul
      ((hy i).mul (hy j))).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hj : Integrable (fun σ => X i σ * ∏ k ∈ s, X k σ) ν.toMeasure :=
    ((hx i).mul (continuous_finsetProd s fun k _ => hx k)).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  simp only [D, A, B, Real.cos_zero, Real.sin_zero, one_mul, zero_mul, add_zero, sub_zero] at hz
  rw [integral_sub (integrable_finsetSum s fun j _ => hi j) hj,
    integral_finsetSum _ (fun j _ => hi j), sub_eq_zero] at hz
  exact hz.symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Pairing
end
