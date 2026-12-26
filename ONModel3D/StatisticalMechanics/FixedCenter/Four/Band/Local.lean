module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Band.Exponent
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Band.Source
import Mathlib.Tactic.FieldSimp

/-! Single-scale bound for the second replica. At the maximal source
the cost is O(p³V), the effective dimension. Interpolating yields a cost
linear in the source and proportional to p^(6α−2). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Band

open Filter MeasureTheory PhaseDiagram
open Five.Band (Space reading continuous_reading massive eventual_trace_square)

def radius (A p : ℝ) := (240*A)⁻¹ * p ^ growth
def unitCost (A : ℝ) := (A+109)*(240*A)

variable {N : ℕ+} {β A p t L : ℝ} {F : Spin N → ℝ}

theorem radius_pos (hA : 0 < A) (hp : 0 < p) : 0 < radius A p := by
  unfold radius
  positivity

theorem unitCost_pos (hA : 0 < A) : 0 < unitCost A := by unfold unitCost; positivity

private theorem coefficient (hA : 0 < A) (hp : 0 < p) :
    4 * (A / scale p ^ (2-r)) * (radius A p * (30*p^2)) = p^4/2 := by
  have h := scale_pos hp
  rw [radius, ← scale_mass hp]
  field_simp
  ring

private theorem price_le {V Y : ℝ} (hA : 0 < A) (hp : 0 < p) (hV : 0 ≤ V)
    (hL : unitCost A ≤ L) (hY : Y ≤ 109*V/p) :
    A * p^3 * V + p^4/2 * Y ≤ radius A p * (L * p^decay * V) := by
  have hb : p^4/2 * Y ≤ 109*p^3*V := by
    refine (mul_le_mul_of_nonneg_left hY (by positivity : 0 ≤ p^4/2)).trans ?_
    field_simp
    linarith
  refine (add_le_add_right hb _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hL (by positivity)) hV)
    (radius_pos hA hp).le)
  rw [radius, unitCost]
  apply le_of_eq
  calc
    _ = (A+109) * (p^growth*p^decay) * V := by rw [shell_cost hp]; ring
    _ = _ := by field_simp

theorem Fields.local_cost (h : Fields β F A) (hF : Continuous F) (hA : 0 < A)
    (hp : 0 < p) (hL : unitCost A ≤ L) (ht : 0 ≤ t) (ht' : t ≤ radius A p) :
    ∀ᶠ k in atTop, ∀ S : Space k →ₗ[ℝ] Space k, S.IsSymmetric → (∀ v, massive (p^2) (S v) = v) →
      (∫ σ, Real.exp (t * (30*p^2*‖S (reading F σ)‖^2))
        ∂(torusLaw N β (dyadicProjection k)).toMeasure) ≤
        Real.exp (t * (L*p^decay*Fintype.card (DyadicTorus k))) := by
  filter_upwards [h _ (scale_pos hp), eventual_trace_square hp] with k hk htr S hS hs
  have hc := ((hS.continuous.comp (continuous_reading hF)).norm.pow 2).const_mul (30*p^2)
  refine Projection.interpolate hc (radius_pos hA hp) ht ht' ?_
  have hu : 4 * (A / scale p ^ (2-r)) * (radius A p * (30*p^2)) * ((p^2)⁻¹ ^ 2) ≤ 1/2 := by
    rw [coefficient hA hp]
    field_simp
    norm_num
  have hτ := scale_pos hp
  rw [scale_cost hp] at hk
  have hh := hk.resolvent (continuous_reading hF) (by positivity) hp hS hs
    (mul_nonneg (radius_pos hA hp).le (by positivity)) hu
  rw [coefficient hA hp] at hh
  simpa only [mul_assoc] using hh.trans (Real.exp_le_exp.mpr (price_le hA hp (by positivity) hL (htr S hS hs)))

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Band
end
