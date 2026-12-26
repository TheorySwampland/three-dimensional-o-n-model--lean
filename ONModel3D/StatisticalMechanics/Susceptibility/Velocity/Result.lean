module

public import ONModel3D.StatisticalMechanics.Susceptibility.Velocity.Upper
public import ONModel3D.StatisticalMechanics.Susceptibility.Velocity.Annulus
public import ONModel3D.StatisticalMechanics.Susceptibility.Velocity.Spike

/-! Combine the two test velocities in secondaxis/window (3)–(5). The
first estimate starts the iteration and the second controls a doubling
of the box radius by the positive-field stiffness. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Velocity

open QuantumFieldTheory.SpinField.NonGaussian (betaChi)
open Moment (X planar)

variable {C h : ℝ} {r : ℕ}

def constant (C : ℝ) := 1 + 12 * 25^3 * C * (1+factor)

theorem constant_pos (hC : 0 < C) : 0 < constant C := by
  have := factor_pos
  unfold constant
  positivity

theorem axes_upper (hC : 0 < C) (hRay : Ray.Estimate C) (hh : 0 < h) (hr : 1 ≤ r)
    (hs : 1 ≤ h^2 * (r : ℝ)^3 * X r) :
    (∑ i : Fin 3, pair (box (3*r)) G (gap (affine r i))) ≤
      (r : ℝ)^5 * ((12 * 25^3 * C * (1 + factor) * r * X r * planar betaChi h) / 2) := by
  have hm := moment_nonneg hh
  have hh' : 1 + factor * (h^2 * (r : ℝ)^3 * X r) ≤
      (1+factor) * (h^2 * (r : ℝ)^3 * X r) := by
    rw [add_mul, one_mul]
    exact add_le_add hs le_rfl
  apply (Finset.sum_le_sum (s := Finset.univ) fun i _ => affine_le hC hRay hh hr i).trans
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  apply (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh' hC.le)
      (by positivity : 0 ≤ 2 * (25 * (r : ℝ))^3 * moment h)) (by norm_num : (0 : ℝ) ≤ 3)).trans
  change _ ≤ (r : ℝ)^5 * ((12 * 25^3 * C * (1 + factor) * r * X r * (h^2 * moment h)) / 2)
  exact le_of_eq (by ring)

theorem large (hC : 0 < C) (hRay : Ray.Estimate C) (hh : 0 < h) (hr : 1 ≤ r)
    (hs : 1 ≤ h^2 * (r : ℝ)^3 * X r) :
    X (2*r) ≤ X r * (1 + constant C * r * planar betaChi h) := by
  have ht := le_of_mul_le_mul_left
    ((axes_lower r).trans (axes_upper hC hRay hh hr hs))
    (show (0 : ℝ) < (r : ℝ)^5 by positivity)
  have hp : 0 ≤ planar betaChi h := mul_nonneg (sq_nonneg _) (moment_nonneg hh)
  have hx := X_pos r
  unfold constant
  linarith only [ht, show 0 ≤ (r : ℝ) * X r * planar betaChi h by positivity]

theorem steps (hC : 0 < C) (hr : Ray.Estimate C) :
    ∃ D : ℝ, 0 < D ∧ Moment.Steps D := by
  refine ⟨constant C, constant_pos hC, fun h hh r hr' => ⟨fun hs => ?_, large hC hr hh hr'⟩⟩
  apply (small hC hr hh hr' hs).trans
  have hm := mass_nonneg hh
  have hf := factor_pos
  unfold constant
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by norm_num) hC.le) (by positivity))

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Velocity
end
