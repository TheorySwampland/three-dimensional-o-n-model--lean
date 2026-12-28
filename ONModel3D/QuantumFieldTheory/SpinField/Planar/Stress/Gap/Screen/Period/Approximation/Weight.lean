module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Period.Approximation.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Support

/-! # A tent weight with a quantitative mass lower bound -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Period

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology
open StatisticalMechanics Construction

namespace Approximation

open Construction.Displacement
open StatisticalMechanics.PhaseDiagram.Pressure (box_card)

variable {R s k : ℕ} {u x : Site}

def tent (s : ℕ) (u x : Site) : ℝ := max ((s : ℝ) - dist x u) 0 / s

def mass (s : ℕ) : ℝ := 2 * ∑ x ∈ box s, tent s 0 x

theorem tent_nonneg (s : ℕ) (u x : Site) : 0 ≤ tent s u x :=
  div_nonneg (le_max_right _ _) (Nat.cast_nonneg _)

theorem tent_zero (hx : x - u ∉ box s) : tent s u x = 0 := by
  have he : (s:ℝ) < dist x u := by
    rw [dist_eq_norm]
    exact lt_of_not_ge (mt mem_box_norm.mpr hx)
  rw [tent, max_eq_right (sub_nonpos.mpr he.le), zero_div]

theorem tent_smooth (hs : 0 < s) (hR : s ≤ R) (hk : R ≤ k*s)
    (hu : u ∈ box (3*R)) : Smooth R k (tent s u) := by
  have hp : 0 < (s:ℝ) := Nat.cast_pos.mpr hs
  have hk' : (R:ℝ) ≤ k * (s:ℝ) := by exact_mod_cast hk
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    apply tent_zero
    intro hx'
    have hsum := add_mem hx' hu
    rw [sub_add_cancel] at hsum
    have hle : s + 3*R ≤ 4*R := by omega
    exact hx (mem_box_norm.mpr ((mem_box_norm.mp hsum).trans (Nat.cast_le.mpr hle)))
  · intro x
    rw [abs_of_nonneg (tent_nonneg ..), tent, div_le_iff₀ hp]
    exact max_le ((sub_le_self _ dist_nonneg).trans ((Nat.cast_le.mpr hR).trans hk'))
      (by positivity)
  intro x y
  rw [tent, tent, ← sub_div, abs_div, abs_of_pos hp, div_mul_eq_mul_div, div_le_iff₀ hp]
  have hd : |max ((s:ℝ) - dist x u) 0 - max ((s:ℝ) - dist y u) 0| ≤ dist x y := by
    refine (abs_max_sub_max_le_abs _ _ _).trans ?_
    rw [sub_sub_sub_cancel_left, abs_sub_comm]
    exact abs_dist_sub_le _ _ _
  exact (mul_le_mul hd hk' (Nat.cast_nonneg _) dist_nonneg).trans_eq (by ring)

theorem mass_bound (hs : 0 < s) : (s:ℝ)^3 ≤ mass s := by
  have hp : 0 < (s:ℝ) := Nat.cast_pos.mpr hs
  have hin : box (s/2) ⊆ box s := fun _ hx =>
    mem_box_norm.mpr ((mem_box_norm.mp hx).trans (Nat.cast_le.mpr (by omega)))
  have hc : (s:ℝ)^3 ≤ (box (s/2)).card := by
    rw [box_card]
    exact_mod_cast Nat.pow_le_pow_left (by omega : s ≤ 2*(s/2)+1) 3
  rw [mass, Finset.mul_sum]
  refine hc.trans ?_
  calc
    _ = ∑ _x ∈ box (s/2), (1:ℝ) := by simp
    _ ≤ ∑ x ∈ box (s/2), 2 * tent s 0 x := by
      refine Finset.sum_le_sum fun x hx => ?_
      rw [tent, dist_zero_right, ← mul_div_assoc, le_div_iff₀ hp]
      have ht : 2 * ‖x‖ ≤ (s:ℝ) :=
        (mul_le_mul_of_nonneg_left (mem_box_norm.mp hx) (by norm_num : (0:ℝ) ≤ 2)).trans
          (by exact_mod_cast (show 2*(s/2) ≤ s by omega))
      linarith only [ht, le_max_left ((s:ℝ) - ‖x‖) 0]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hin
      (fun x _ _ => mul_nonneg (by norm_num) (tent_nonneg ..))

theorem mass_pos (hs : 0 < s) : 0 < mass s :=
  lt_of_lt_of_le (by positivity) (mass_bound hs)

end Approximation

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Period
end
