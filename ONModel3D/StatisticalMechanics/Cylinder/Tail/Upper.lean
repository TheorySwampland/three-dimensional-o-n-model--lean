module

public import ONModel3D.StatisticalMechanics.Cylinder.Displacement.Uniform
public import ONModel3D.StatisticalMechanics.Cylinder.Excess.Scale
import Mathlib.Tactic

/-! All fixed positive multiples of the upper scaled field remain
above the inverse-square threshold and vanish per site. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Tail

open Filter
open Excess (upper)
open Shape (widths width_pos)

variable {N L b d : ℕ+} {β ρ m δ c h₀ : ℝ}

theorem upper_small (hρ : 0 < ρ) (hm : 0 < m) (hc : 0 < c) (hd : δ ≤ 1)
    (hh : 0 < h₀) :
    ∀ᶠ L in widths, ∀ t : ℝ, t ≤ c * upper δ L → Shape.field L ρ m t ≤ h₀ := by
  filter_upwards [Skew.width_limit.eventually_ge_atTop (ρ*c/(h₀*m))] with L hL t ht
  have hp := width_pos L
  have hu : upper δ L ≤ L.val :=
    (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast L.pos) hd).trans_eq (Real.rpow_one _)
  have he := (div_le_iff₀ (mul_pos hh hm)).mp hL
  rw [Shape.field,div_le_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_left
    (ht.trans (mul_le_mul_of_nonneg_left hu hc.le)) hρ.le).trans ?_
  linarith only [mul_le_mul_of_nonneg_right he hp.le]

private theorem upper_large (hρ : 0 < ρ) (hm : 0 < m) (hc : 0 < c) (hδ : 0 < δ) :
    ∀ᶠ L in widths, (L.val:ℝ)^(-(2:ℝ)) ≤ Shape.field L ρ m (c * upper δ L) := by
  filter_upwards [(Excess.upper_far hδ).eventually_ge_atTop (m/(ρ*c))] with L hL
  have hp := width_pos L
  have he := (div_le_iff₀ (mul_pos hρ hc)).mp hL
  rw [Shape.field,Real.rpow_neg hp.le,Real.rpow_two,inv_le_iff_one_le_mul₀ (by positivity)]
  field_simp
  linarith only [he]

private theorem size (he : Even L.val) (hb : b = L ∨ b = 2*L) (hd : d = L ∨ d = 2*L) :
    Selected.Size 2 L L b d := by
  have aux (a : ℕ+) (ha : a = L ∨ a = 2*L) :
      Even a.val ∧ L.val ≤ a.val ∧ a.val ≤ 2*L.val := by
    rcases ha with rfl | rfl
    · exact ⟨he,le_rfl,by omega⟩
    change Even (2*L.val) ∧ L.val ≤ 2*L.val ∧ 2*L.val ≤ 2*L.val
    exact ⟨even_two_mul _,by omega,le_rfl⟩
  obtain ⟨h₁,h₂,h₃⟩ := aux b hb
  obtain ⟨h₄,h₅,h₆⟩ := aux d hd
  exact ⟨he,h₁,h₄,le_rfl,h₂,h₅,by omega,h₃,h₆⟩

theorem of_uniform (hu : Displacement.Uniform N β 2 h₀) (hh : 0 < h₀)
    (hρ : 0 < ρ) (hm : 0 < m) (hδ : 0 < δ) (hd : δ < 1/32) :
    ∀ c : ℝ, 0 < c →
      Displacement.Posterior N β (fun L => Shape.field L ρ m (c * upper δ L)) := by
  intro c hc α hα P
  filter_upwards [hu α hα P,Shape.even,upper_large hρ hm hc hδ,
    upper_small hρ hm hc (by linarith : δ ≤ 1) hh] with L hL he hl hs b d hb hd
  exact hL L b d (size he hb hd) _ hl (hs _ le_rfl)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Tail
