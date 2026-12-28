module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Weight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Prediction

/-! The reverse comparison on the wall keeps the small signed
response. The cutoff estimate also applies when the absolute first
moment is small before the update. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

namespace Heat

open Real

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {r : ℕ} {X : Observable} {γ c C a D q M U : ℝ}

/-- The two deterministic inequalities after absorbing polynomial
losses. They are independent of the lattice, plan and measurement. -/
structure Weights (γ c C a D q M : ℝ) : Prop where
  positive : 0 < a / 4 * M
  rare : D * M ^ q * exp (-(a * M)) ≤ exp (-(a / 4 * M)) * exp (-(a / 4 * M))
  estimate : exp (-(a / 4 * M)) + D * M ^ q * √(C * exp (-(c * (a / 4 * M) ^ γ))) ≤
    2 * exp (-(rate γ c a * M ^ γ))

theorem eventually_weights (D q : ℝ) (hγ : 0 < γ) (hγ' : γ ≤ 1) (hc : 0 < c) (hC : 0 ≤ C)
    (ha : 0 < a) : ∀ᶠ M : ℝ in atTop, Weights γ c C a D q M := by
  filter_upwards [threshold D q ha, cost D q hγ hγ' hc hC ha,
    eventually_gt_atTop (0 : ℝ)] with M h₁ h₂ h₃
  exact ⟨by positivity, h₁, h₂⟩

theorem Weights.prediction (hw : Weights γ c C a D q M)
    (hp : ReverseAt ν r γ c C) (hν : IsFreeBoundaryState betaChi ν)
    (hr : 0 < r) (hU : 0 < U) (hX : Measurable X) (hs : DependsOn X (box r : Set Site))
    (hi : Integrable X ν.toMeasure) (hQ : MemLp X 2 (freeCube r).toMeasure)
    (hsmall : wallReading ν X r ≤ U * (D * M ^ q * exp (-(a * M))))
    (hsq : √(∫ σ, X σ ^ 2 ∂(freeCube r).toMeasure) ≤ U * (D * M ^ q)) :
    Fixed.prediction X r ≤ 2 * U * exp (-(rate γ c a * M ^ γ)) := by
  have h₁ := hsmall.trans (mul_le_mul_of_nonneg_left hw.rare hU.le)
  rw [← mul_assoc] at h₁
  refine (hp.prediction_le hν hr hw.positive.le (by positivity) hX hs hi hQ h₁).trans ?_
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_right hsq (sqrt_nonneg _))).trans ?_
  simpa only [mul_add, ← mul_assoc, mul_comm U (2 : ℝ)] using
    mul_le_mul_of_nonneg_left hw.estimate hU.le

end Heat

theorem PreservesWall.le_integral {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {r : ℕ} {X : Observable} (hw : PreservesWall ν r) (hr : 0 < r)
    (hX : Measurable X) (hs : DependsOn X (box r : Set Site)) (hi : Integrable X ν.toMeasure) :
    wallReading ν X r ≤ ∫ σ, |X σ| ∂ν.toMeasure := by
  obtain ⟨d, hd, he⟩ := hw.test hr hX hi hs
  rw [he]
  have ho := hi.mul_bdd hd.measurable.aestronglyMeasurable (c := 1)
    (.of_forall fun σ => by rw [Real.norm_eq_abs]; exact hd.unit σ)
  refine integral_mono ho hi.abs fun σ => ?_
  change X σ * d σ ≤ |X σ|
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (hd.unit σ)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {r : ℕ} {X : Observable} {γ c C a D q M U : ℝ}

theorem Heat.Weights.cutoff (hw : Heat.Weights γ c C a D q M)
    (hp : ReverseAt ν r γ c C) (hν : IsFreeBoundaryState betaChi ν)
    (hr : 0 < r) (hU : 0 < U) (hX : Measurable X) (hs : DependsOn X (box r : Set Site))
    (hi : Integrable X ν.toMeasure) (hQ : MemLp X 2 (freeCube r).toMeasure)
    (hsmall : (∫ σ, |X σ| ∂ν.toMeasure) ≤ U * (D * M ^ q * Real.exp (-(a * M))))
    (hsq : Real.sqrt (∫ σ, X σ ^ 2 ∂(freeCube r).toMeasure) ≤ U * (D * M ^ q)) :
    Fixed.prediction X r ≤ 2 * U * Real.exp (-(Heat.rate γ c a * M ^ γ)) :=
  hw.prediction hp hν hr hU hX hs hi hQ
    (((preservesWall_state hν r).le_integral hr hX hs hi).trans hsmall) hsq

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
