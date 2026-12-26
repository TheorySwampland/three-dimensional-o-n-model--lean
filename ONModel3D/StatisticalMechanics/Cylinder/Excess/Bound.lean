module

public import ONModel3D.StatisticalMechanics.Cylinder.Excess.Scale
import Mathlib.Tactic

/-! The zero pole bounds the scaled second derivative by a constant times the square
of the upper endpoint. A common bound applies to the two different volumes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Excess

open Filter MeasureTheory
open scoped Topology

variable {N L R : ℕ+} {β ρ m δ ε : ℝ}

open Shape (widths longitudinal Estimate)

theorem derivative_bound {b B C t : ℝ} (hB : 1 ≤ B) (hb : B ≤ b)
    (hC : 0 < C) (hc : Shape.curvature 1 t ≤ 1/t^2+C)
    (ht : B⁻¹ ≤ t)
    (he : b^2 * |longitudinal N L β ρ m 1 t - Shape.d N * Shape.curvature 1 t| ≤ 1) :
    |longitudinal N L β ρ m 1 t| ≤ (1 + |Shape.d N| * (1+C)) * B^2 := by
  have hB' := zero_lt_one.trans_le hB
  have ht' := (inv_pos.mpr hB').trans_le ht
  have ht₁ : 1/t^2 ≤ B^2 := by
    rw [one_div, ← inv_pow]
    exact pow_le_pow_left₀ (inv_pos.mpr ht').le ((inv_le_comm₀ ht' hB').mpr ht) _
  have hm₀ : 0 ≤ Shape.curvature 1 t := by
    rw [Shape.curvature_eq Nat.one_pos ht']
    exact add_nonneg (by positivity) (Shape.regularPart_nonneg 1 t)
  have hj : Shape.curvature 1 t ≤ (1+C) * B^2 := by
    rw [add_mul, one_mul]
    exact hc.trans (add_le_add ht₁ (le_mul_of_one_le_right hC.le (one_le_pow₀ hB)))
  have hf := (le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀ (hB.trans hb) (n := 2))).trans he
  have hh := abs_sub_le (longitudinal N L β ρ m 1 t) (Shape.d N * Shape.curvature 1 t) 0
  rw [sub_zero, sub_zero, abs_mul, abs_of_nonneg hm₀] at hh
  linarith only [hh, hf, one_le_pow₀ hB (n := 2), mul_le_mul_of_nonneg_left hj (abs_nonneg (Shape.d N))]

theorem bound (hδ : 0 < δ) (he : Estimate N β ρ m 1 (lower δ) (upper δ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ L in widths, ∀ t ∈ Set.Icc (lower δ L) (2 * (upper δ L / 4)),
      (upper δ L / 4) ^ 2 * |curvature N L β ρ m t| ≤ C * upper δ L ^ 4 := by
  obtain ⟨C,hC,hc⟩ := Shape.curvature_le Nat.one_pos
  let D := 1 + |Shape.d N| * (1+C)
  have hd : 0 < D := by unfold D; positivity
  refine ⟨24*D, by positivity, ?_⟩
  filter_upwards [(upper_far hδ).eventually_ge_atTop 1, he 1 zero_lt_one,
    double_width.eventually (he 1 zero_lt_one)] with L hB h₁ h₂ t ht
  let B := upper δ L
  have hbb := upper_double hδ L
  have hp : 0 < t := (lower_pos _ _).trans_le ht.1
  have ht₀ : lower δ L ≤ 4*t := ht.1.trans (by linarith)
  have ht₁ : t ≤ 2*upper δ L := by linarith only [ht.2, hB]
  have ht₂ : 4*t ≤ 2*upper δ (2*L) := by linarith only [ht.2, hbb]
  have hu : |longitudinal N L β ρ m 1 t| ≤ D * B^2 :=
    derivative_bound hB le_rfl hC (hc t hp) ((lower_eq δ L).symm.trans_le ht.1)
      (h₁ t ⟨ht.1, ht₁⟩)
  have hv : |longitudinal N (2*L) β ρ m 1 (4*t)| ≤ D * B^2 :=
    derivative_bound hB hbb hC (hc (4*t) (by positivity))
      ((lower_eq δ L).symm.trans_le ht₀) (h₂ (4*t) ⟨(lower_double hδ L).trans ht₀, ht₂⟩)
  have hk : |curvature N L β ρ m t| ≤ 24*D*B^2 := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<16),
      abs_of_pos (by norm_num : (0:ℝ)<8)]
    linarith only [hu,hv]
  calc
    _ ≤ B^2 * (24*D*B^2) := by
      exact mul_le_mul (by change (B/4)^2 ≤ _; have : 1 ≤ B := hB; gcongr; linarith)
        hk (abs_nonneg _) (sq_nonneg _)
    _ = _ := by unfold B; ring

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Excess
end
