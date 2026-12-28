module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Equation
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Orientation
import Mathlib.Tactic.Linarith

/-!
# Neutrality and charge conjugation

A common rotation reverses the cosine of every nonneutral charge for a
suitable choice of angle. A single reflection reverses all the sines.
Thus only neutral cosines can contribute to the signed response.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed

open StatisticalMechanics StatisticalMechanics.PhaseDiagram NonGaussian

namespace Charge

/-- Sum of the integer charges on the lattice. -/
def total (k : Site →₀ ℤ) : ℤ := ∑ x ∈ k.support, k x

theorem sine_cylinder (k : Site →₀ ℤ) : IsCylinderProbe (sine k) := by
  obtain ⟨R, hR⟩ := (eventually_subset_box k.support).exists
  refine ⟨.of_continuous (continuous_sine k), R, ?_⟩
  intro σ τ e
  refine congrArg XY.im (Finsupp.prod_congr fun x hx => ?_)
  rw [e x (hR hx)]

theorem phase_rotate (k : Site →₀ ℤ) (σ : SpinConfiguration 2) (z : Circle) :
    phase k (rotateConfig (XY.spinMul z) σ) = z ^ total k * phase k σ := by
  have h (x : Site) : XY.point (rotateConfig (XY.spinMul z) σ x) = z * XY.point (σ x) :=
    XY.point_rotate _ _
  have hp (S : Finset Site) : (∏ x ∈ S, z ^ k x) = z ^ (∑ x ∈ S, k x) := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, zpow_add]
  simp only [phase, Finsupp.prod, h, mul_zpow, Finset.prod_mul_distrib, hp, total]

theorem phase_conjugate (k : Site →₀ ℤ) (σ : SpinConfiguration 2) :
    phase k (rotateConfig XY.spinConjugation σ) = (phase k σ)⁻¹ := by
  have h (x : Site) : XY.point (rotateConfig XY.spinConjugation σ x) = (XY.point (σ x))⁻¹ :=
    XY.point_conjugation _
  simp only [phase, Finsupp.prod, h, inv_zpow, Finset.prod_inv_distrib]

theorem cosine_reverse {k : Site →₀ ℤ} (hk : total k ≠ 0) :
    ∃ z : Circle, cosine k ∘ rotateConfig (XY.spinMul z) = -cosine k := by
  let z := Circle.exp (Real.pi / total k)
  have h : z ^ total k = Circle.exp Real.pi := by
    unfold z
    rw [← Circle.exp_intCast_mul,
      mul_div_cancel₀ _ (Int.cast_ne_zero.mpr hk)]
  refine ⟨z, ?_⟩
  funext σ
  simp [Function.comp, cosine, phase_rotate, h, XY.re, Circle.coe_exp]

theorem sine_reverse (k : Site →₀ ℤ) :
    sine k ∘ rotateConfig XY.spinConjugation = -sine k := by
  funext σ
  simp [Function.comp, sine, phase_conjugate, XY.im]

end Charge

namespace IsCylinderDual

open Charge

variable {c : Part} {U X : Observable} {L : Observable → Tensor}

theorem vanishing (h : IsCylinderDual c U L) (hX : IsCylinderProbe X)
    (O : SpinSpace 2 ≃ₗᵢ[ℝ] SpinSpace 2) (ho : X ∘ rotateConfig O = -X) : L X = 0 := by
  have he := h.invariant hX O
  rw [ho, ← neg_one_smul ℝ X, h.map_smul hX, neg_one_smul] at he
  ext i j
  have hi : -(L X i j) = L X i j := congrFun (congrFun he i) j
  change L X i j = 0
  linarith

theorem sine_zero (h : IsCylinderDual c U L) (k : Site →₀ ℤ) : L (sine k) = 0 :=
  h.vanishing (sine_cylinder k) _ (sine_reverse k)

theorem cosine_zero (h : IsCylinderDual c U L) {k : Site →₀ ℤ}
    (hk : total k ≠ 0) : L (cosine k) = 0 := by
  obtain ⟨z, hz⟩ := cosine_reverse hk
  exact h.vanishing (cosine_cylinder k) _ hz

end IsCylinderDual

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed
end
