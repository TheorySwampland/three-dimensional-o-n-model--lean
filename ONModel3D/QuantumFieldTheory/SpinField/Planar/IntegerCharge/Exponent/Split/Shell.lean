module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Split.Setup
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Window.Point

/-! A cube translated by six inner radii along the first axis stays
between four and eight inner radii from both endpoints. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Split

open NonGaussian
open StatisticalMechanics.PhaseDiagram.Pressure (box_card)

theorem shell (i : ℕ) (u v : Site) (huv : ‖u-v‖ ≤ (2:ℝ)^i) :
    ∃ E : Finset Site, ((2:ℝ)^i)^3 ≤ E.card ∧ ∀ z ∈ E, Shell i u z ∧ Shell i v z := by
  let c : Site := u + Pi.single 0 (6 * (2:ℤ)^i)
  have hc : dist c u = 6 * (2:ℝ)^i := by
    rw [dist_eq_norm, show c - u = Pi.single 0 (6 * (2:ℤ)^i) from add_sub_cancel_left _ _,
      Pi.norm_single, Int.norm_eq_abs]
    push_cast
    exact abs_of_nonneg (by positivity)
  refine ⟨(box (2^i)).image (c + ·), ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ (add_right_injective c), box_card]
    exact_mod_cast Nat.pow_le_pow_left (show (2:ℕ)^i ≤ 2 * 2^i + 1 by omega) 3
  intro z hz
  have hz' : dist z c ≤ (2:ℝ)^i := by
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
    rw [dist_eq_norm, add_sub_cancel_left]
    simpa using Critical.mem_box_norm.mp hy
  have h (a : Site) (ha : dist u a ≤ (2:ℝ)^i) : Shell i a z := by
    rw [Shell, ← dist_eq_norm, Nat.cast_pow, Nat.cast_two, pow_add]
    have hd := dist_triangle_right z a u
    have hu := dist_triangle z c u
    have hl := dist_triangle_right c u z
    have hv := dist_triangle z a u
    rw [dist_comm a u] at hd hv
    rw [dist_comm c z,dist_comm u z] at hl
    constructor <;> linarith only [ha,hc,hz',hd,hu,hl,hv]
  exact ⟨h u (by rw [dist_self]; positivity),h v (by rwa [dist_eq_norm])⟩

theorem shell_norm {i : ℕ} {u z : Site} (hs : Shell i u z) :
    (∑ a, ((z-u) a).natAbs) ≤ 2^(i+5) :=
  Threshold.Window.shell_natAbs hs.2

theorem shell_close {i j : ℕ} {x u w : Site} (hij : i + 5 ≤ j)
    (hs : Shell i u w) (hx : Band j x u) : ‖x-w‖ ≤ 128 * (2:ℝ)^j := by
  have h := hs.2
  rw [Nat.cast_pow, Nat.cast_two] at h
  have ht := dist_triangle_right x w u
  simp only [dist_eq_norm] at ht
  linarith only [ht,h,hx.2,pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hij,
    show 0 < (2:ℝ)^j by positivity]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Split
