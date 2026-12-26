module

public import ONModel3D.StatisticalMechanics.Susceptibility.Velocity.Limit
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Radial.Excess
import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Third.Sum

/-! A fixed enlargement of a box at the free threshold changes its mass by
at most a constant factor. This bounds the denominator in the two tests. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Velocity

open PhaseDiagram
open QuantumFieldTheory.SpinField
open NonGaussian.Threshold (free_at_chi)
open Critical (slidingConstant slidingConstant_pos)
open Moment (X)

variable {r : ℕ}

/-- A common bound for the cost of the field in a region inside Q_{3r}. -/
def factor : ℝ := 7^3 * (36 * slidingConstant)

theorem factor_pos : 0 < factor := by
  have := slidingConstant_pos
  unfold factor
  positivity

theorem six_le (hr : 1 ≤ r) : X (6*r) ≤ 36 * slidingConstant * X r := by
  have hp : (0 : ℝ) < r := by exact_mod_cast hr
  have h : X (6*r) / ((6*r : ℕ) : ℝ)^2 ≤ slidingConstant * (X r / (r : ℝ)^2) :=
    NonGaussian.Threshold.boxSum_scale free_at_chi hr (by omega)
  apply ((div_le_iff₀ (by positivity : (0 : ℝ) < ((6*r : ℕ) : ℝ)^2)).mp h).trans_eq
  push_cast
  field_simp
  ring

theorem card_le {S : Finset Site} (hr : 1 ≤ r) (hS : S ⊆ box (3*r)) :
    (S.card : ℝ) ≤ (7*(r : ℝ))^3 := by
  have h : (1 : ℝ) ≤ r := by exact_mod_cast hr
  apply (Nat.cast_le.mpr (Finset.card_le_card hS)).trans
  rw [Decay.Radial.card_box]
  push_cast
  exact pow_le_pow_left₀ (by positivity) (by linarith only [h]) 3

theorem denominator {S : Finset Site} (hr : 1 ≤ r) (hS : S ⊆ box (3*r)) :
    pair S G (fun _ _ => 1) ≤ factor * ((r : ℝ)^3 * X r) := by
  have hx := X_pos (6*r)
  calc
    _ ≤ ∑ _x ∈ S, X (6*r) := by
      refine Finset.sum_le_sum fun x hmem => ?_
      simp only [mul_one]
      apply (Finset.sum_le_sum_of_subset_of_nonneg hS (fun _ _ _ => G_nonneg _)).trans
      apply (Decay.Far.sum_translate G G_nonneg (hS hmem)).trans
      rw [G_sum, show 2*(3*r) = 6*r by omega]
      exact half_le_self hx.le
    _ = S.card * X (6*r) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (7*(r : ℝ))^3 * (36 * slidingConstant * X r) :=
      mul_le_mul (card_le hr hS) (six_le hr) hx.le (by positivity)
    _ = _ := by unfold factor; ring

theorem compare {C h : ℝ} (hC : 0 < C) (hRay : Ray.Estimate C) (hh : 0 < h)
    {S : Finset Site} (hr : 1 ≤ r) (hS : S ⊆ box (3*r))
    {f : Site → ℝ} {F : ∀ L : Threshold.Side, Threshold.Cube L → ℝ}
    (hf : ∀ x ∈ S, Filter.Tendsto (fun L => F L (Threshold.project L x))
      Filter.atTop (nhds (f x)))
    {b : Threshold.Side → ℝ} {B : ℝ} (hb : Filter.Tendsto b Filter.atTop (nhds B))
    (hu : ∀ L, pair Finset.univ (periodic h L) (gap (F L)) ≤ b L) (hB : 0 ≤ B) :
    pair S G (gap f) ≤ C * (1 + factor * (h^2 * (r : ℝ)^3 * X r)) * B := by
  apply (local_le hC hRay hh S hf hb hu).trans
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) hC.le) hB
  exact (mul_le_mul_of_nonneg_left (denominator hr hS) (sq_nonneg h)).trans_eq (by ring)

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Velocity
end
