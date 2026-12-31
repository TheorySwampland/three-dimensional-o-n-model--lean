module

public import ONModel3D.StatisticalMechanics.Cylinder.Propagate.Definition
public import ONModel3D.StatisticalMechanics.Cylinder.High.Separated
import ONModel3D.StatisticalMechanics.Cylinder.Taylor.Estimate
import ONModel3D.StatisticalMechanics.Cylinder.Expansion.Result
import Mathlib.Tactic

/-! The quadratic coefficient of the transverse spectrum at the upper
end of the field window is the bulk field stiffness. The estimate holds
for every integral frequency, with a fourth power of the height. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Taylor

open Filter
open Shape (Frequency Box height width_pos scaledSpectrum)
open Expansion (angle mode)

variable {N B L : ℕ+} {β ρ m h₀ d : ℝ} {M : ℕ} [NeZero M]

private theorem zero_phase (x : Box L M) :
    (∏ i, Real.cos (angle L M 0 x i)) = 1 := by
  refine Finset.prod_eq_one fun i _ => ?_
  have hz : mode M 0 i = 0 := by fin_cases i <;> simp [mode]
  simp [angle, hz]

private theorem difference (L : ℕ+) (M : ℕ) [NeZero M] (β ρ m t : ℝ)
    {j : Fin N} (hj : j ≠ 0) (k : Frequency) :
    Shape.spectrum N L β ρ m M t j 0 - Shape.spectrum N L β ρ m M t j k =
      ∑ x, kernel L M j β (Shape.field L ρ m t) x * loss k x := by
  rw [Expansion.spectrum L M β ρ m t hj 0, Expansion.spectrum L M β ρ m t hj k,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [zero_phase, ← mul_sub]
  rfl

private theorem scaled (L : ℕ+) (M : ℕ) [NeZero M] (β : ℝ) (hρ : 0 < ρ) (hm : 0 < m)
    (t : ℝ) {j : Fin N} (hj : j ≠ 0) (k : Frequency) :
    t^2 * (scaledSpectrum N L β ρ m M t j 0 - scaledSpectrum N L β ρ m M t j k) =
      drop L M j β (Shape.field L ρ m t) k / ρ := by
  have he (y : ℝ) : t^2 * (ρ/m^2 * (y / (L.val:ℝ)^2)) =
      (Shape.field L ρ m t)^2 * (L.val:ℝ)^2 * y / ρ := by
    have hl := width_pos L
    rw [Shape.field]
    field_simp
  rw [scaledSpectrum, scaledSpectrum, ← mul_sub, ← sub_div, difference L M β ρ m t hj k]
  exact he _

theorem expansion (hN : 2 ≤ N.val) (hβ : 0 < β) (hρ : 0 < ρ) (hm : 0 < m)
    (hδ : 0 < d) (hd : d < 1/1000) (hh₀ : 0 < h₀) (hB : M ≤ B.val)
    (htail : High.Mesoscopic N β B h₀) (hc : Mass.Close N β ρ m M d) :
    Propagate.Expansion N β ρ m M d := by
  refine ⟨bound β h₀ M / ρ, div_pos (bound_pos hβ h₀ M) hρ, ?_⟩
  filter_upwards [hc, sparse hρ hm hδ hd hh₀ hB htail] with L hL hs t ht j hj k
  obtain ⟨hh,hu,hx⟩ := hs t ht j hj
  have h := estimate hN hj hβ hh hu hd hx ((hL t ht).2 j hj) k
  rw [scaled L M β hρ hm t hj k, div_mul_eq_mul_div, ← sub_div, abs_div, abs_of_pos hρ,
    div_mul_eq_mul_div, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right h hρ.le

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Taylor
