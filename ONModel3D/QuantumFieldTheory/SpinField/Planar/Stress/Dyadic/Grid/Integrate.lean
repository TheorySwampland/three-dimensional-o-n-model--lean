module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Increment

/-! # Gaussian integration of the two endpoint estimates -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Grid

open Critical Critical.Interaction NonGaussian MeasureTheory Filter
open StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation (signedPermutation)
open scoped Topology


open StatisticalMechanics.FixedCenter.Five

namespace Difference

variable {I : Type} [Fintype I] {ℓ F : ℝ}

private theorem weighted_envelope (ℓ F : ℝ) (x z : I × Fin 2 → ℝ) :
    Integrable (fun y => Heat.pdf 1 x y * (2 * dimension I * F * envelope ℓ x z y)) volume ∧
    (∫ y, Heat.pdf 1 x y * (2 * dimension I * F * envelope ℓ x z y)) =
      2 * dimension I * F *
        (1 + twelfth x + twelfth (step ℓ x z) + Fintype.card (I × Fin 2) * noiseMoment) := by
  let g := fun y => 2 * dimension I * F * envelope ℓ x z y
  have hm : Measurable g := by
    have ht : Measurable (twelfth (J := I × Fin 2)) :=
      Finset.measurable_fun_sum _ (fun i _ => (measurable_pi_apply i).pow_const _)
    exact measurable_const.mul (measurable_const.add (ht.comp (measurable_id.sub measurable_const)))
  have hi : Integrable (fun ξ => g (x + ξ)) (noise I) := by
    simp only [g, envelope, add_sub_cancel_left]
    exact ((integrable_const _).add (noise_integral I).1).const_mul _
  obtain ⟨hu, he⟩ := integrate_pdf x hm hi
  refine ⟨hu, he.trans ?_⟩
  simp only [g, envelope, add_sub_cancel_left]
  rw [integral_const_mul, integral_add (integrable_const _) (noise_integral I).1,
    integral_const, probReal_univ, one_smul, (noise_integral I).2]

theorem integral_difference {f : (I × Fin 2 → ℝ) → ℝ}
    (hℓ : 1 ≤ ℓ) (hF : 0 ≤ F) (hf : Majorized F f) (hm : Measurable f)
    (x z : I × Fin 2 → ℝ) (hx : Integrable (fun ξ => f (x + ξ)) (noise I))
    (hz : Integrable (fun ξ => f (z + ξ)) (noise I)) :
    |ℓ * ((∫ ξ, f (x + ξ) ∂noise I) - ∫ ξ, f (z + ξ) ∂noise I)| ≤
      4 * dimension I * F *
      (1 + Fintype.card (I × Fin 2) * noiseMoment + twelfth x + twelfth z +
        twelfth (step ℓ x z)) := by
  obtain ⟨hx', ex⟩ := integrate_pdf x hm hx
  obtain ⟨hz', ez⟩ := integrate_pdf z hm hz
  obtain ⟨iu, hu⟩ := weighted_envelope ℓ F x z
  obtain ⟨iv, hv⟩ := weighted_envelope ℓ F z x
  rw [← ex, ← ez, ← integral_sub hx' hz', ← integral_const_mul]
  refine abs_integral_le_integral_abs.trans ((integral_mono
    (((hx'.sub hz').const_mul ℓ).abs) (iu.add iv) (two_sides hℓ hF hf x z)).trans ?_)
  simp only [Pi.add_apply]
  rw [integral_add iu iv, hu, hv, twelfth_step ℓ x z]
  have hd := dimension_pos I
  linarith only [mul_nonneg (by positivity : 0 ≤ 2 * dimension I * F)
    (add_nonneg (twelfth_nonneg x) (twelfth_nonneg z))]

end Difference

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Grid
end
