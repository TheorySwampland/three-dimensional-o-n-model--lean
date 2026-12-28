module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Noise
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Posterior.Density

/-! # A one-sided bound for displaced Gaussian reports -/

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

def step {J : Type} (ℓ : ℝ) (x z : J → ℝ) : J → ℝ :=
  fun u => ℓ * (z u - x u)

theorem twelfth_step {J : Type} [Fintype J] (ℓ : ℝ) (x z : J → ℝ) :
    twelfth (step ℓ z x) = twelfth (step ℓ x z) := by
  apply Finset.sum_congr rfl
  intro u _
  rw [step, step, ← neg_sub, mul_neg, Even.neg_pow (by decide : Even 12)]

private def energy {J : Type} [Fintype J] (x y : J → ℝ) :=
  (∑ u, (y u - x u)^2) / 2

private theorem pdf_eq (x y : I × Fin 2 → ℝ) :
    Heat.pdf 1 x y = ((2 * Real.pi) ^ Fintype.card I)⁻¹ * Real.exp (-energy x y) := by
  simpa only [energy, Posterior.likelihood, neg_div] using!
    Posterior.gaussian_product (fun i (_ : Unit) => x i) y ()

private theorem energy_sub {J : Type} [Fintype J] (hℓ : 1 ≤ ℓ) (x z y : J → ℝ) :
    ℓ * (energy z y - energy x y) ≤
      ∑ i, ((step ℓ x z i)^2 + (y i - x i)^2) := by
  rw [energy, energy, ← sub_div, ← Finset.sum_sub_distrib,
    Finset.sum_div, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  unfold step
  have h := mul_nonneg (mul_nonneg (sub_nonneg.mpr hℓ) (by positivity : 0 ≤ ℓ))
    (sq_nonneg (z i - x i))
  linarith only [h, sq_nonneg (ℓ * (z i - x i) + (y i - x i)), sq_nonneg (y i - x i)]

theorem pdf_sub (hℓ : 1 ≤ ℓ) (x z y : I × Fin 2 → ℝ) :
    ℓ * (Heat.pdf 1 x y - Heat.pdf 1 z y) ≤
      Heat.pdf 1 x y * ∑ i, ((step ℓ x z i)^2 + (y i - x i)^2) := by
  have h : Heat.pdf 1 x y * (-energy z y + energy x y + 1) ≤ Heat.pdf 1 z y := by
    refine (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (Heat.pdf_nonneg _ _ _)).trans_eq ?_
    rw [pdf_eq, pdf_eq, mul_assoc, ← Real.exp_add, show
      -energy x y + (-energy z y + energy x y) = -energy z y by ring]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (energy_sub hℓ x z y) (Heat.pdf_nonneg _ _ _))
  linarith only [mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ ℓ)]

theorem integrate_pdf {f : (I × Fin 2 → ℝ) → ℝ} (x : I × Fin 2 → ℝ)
    (hm : Measurable f) (hi : Integrable (fun ξ => f (x + ξ)) (noise I)) :
    Integrable (fun y => Heat.pdf 1 x y * f y) volume ∧
      (∫ y, Heat.pdf 1 x y * f y) = ∫ ξ, f (x + ξ) ∂noise I := by
  have hd : Measurable (Heat.pdf 1 x) := by
    have h : Measurable fun y : I × Fin 2 → ℝ => (x, y) := measurable_const.prodMk measurable_id
    have hm' := (Heat.continuous_pdf (ι := I × Fin 2) 1).measurable.comp h
    exact hm'
  have hg : Measurable fun ξ => x + ξ := measurable_const.add measurable_id
  have he : (noise I).map (fun ξ => x + ξ) =
      volume.withDensity (fun y => ENNReal.ofReal (Heat.pdf 1 x y)) := by
    simpa only [one_smul] using! Heat.noise_density one_pos x
  have hj := (integrable_map_measure hm.aestronglyMeasurable hg.aemeasurable).mpr hi
  rw [he, integrable_withDensity_iff hd.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at hj
  rw [← integral_map hg.aemeasurable hm.aestronglyMeasurable, he,
    integral_withDensity_eq_integral_toReal_smul hd.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simpa only [ENNReal.toReal_ofReal (Heat.pdf_nonneg _ _ _), smul_eq_mul, mul_comm (Heat.pdf _ _ _)] using
    And.intro hj (Eq.refl (∫ y, Heat.pdf 1 x y * f y))

end Difference

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Grid
end
