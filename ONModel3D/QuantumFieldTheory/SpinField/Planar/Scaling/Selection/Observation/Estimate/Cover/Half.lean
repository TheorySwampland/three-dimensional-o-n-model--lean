module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Cover.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Cover.Mask
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Halving the plateau leaves room for the averaging of the velocity
field. This costs only a constant in the inverse prediction radius. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Cover

open Critical

variable {n m H J M k : ℕ} {a : Spacing} {h s N : ℝ} {x : Fin n → Site}
    {v : Flow n} {z : Site} {i : Fin n}

theorem Layout.mask_bound (p : Layout m H M x) (hn : 0 < n)
    (hp : Plateau a H x (v x)) (hf : ∀ y, y ∉ box (M-2) → ∀ j, v x j y = 0)
    (hN : 1 ≤ N) (hr : ∀ j, |radial a (v x) j (x i + z)| ≤ N * radius a (unpack k).1) :
    |mask a m M hn v x i k z| ≤ N := by
  rcases hc : (unpack k).2 with j|⟨l,j⟩
  · exact mask_of_radial hn hc (zero_le_one.trans hN) (hr j)
  exact (p.mask_tensor hn hp hf hc i z).trans hN

theorem half_step_inverse (a : Spacing) (hj : 4096 ≤ J) (hH : 32*J ≤ H) :
    (a.val * stepRadius (H/2) J)⁻¹ ≤ 128 * (J:ℝ) * (a.val * H)⁻¹ := by
  have ha : 0 < a.val := a.property
  have h₀ : 0 < H := by omega
  have h₁ : 0 < 16*J := by omega
  have ht : 1 ≤ stepRadius (H/2) J := (Nat.le_div_iff_mul_le h₁).mpr (by omega)
  have hr := (Nat.mod_lt (H/2) h₁).le.trans
    (Nat.le_mul_of_pos_right (16*J) (show 0 < stepRadius (H/2) J from ht))
  have he : H/2 = H/2 % (16*J) + 16*J*stepRadius (H/2) J := (Nat.mod_add_div _ _).symm
  have hb : H ≤ 128*J*stepRadius (H/2) J := by
    rw [show 128*J*stepRadius (H/2) J = 8*(16*J*stepRadius (H/2) J) by ring]
    omega
  have hh : (H:ℝ) ≤ 128 * (J:ℝ) * stepRadius (H/2) J := by exact_mod_cast hb
  rw [← div_eq_mul_inv,inv_le_iff_one_le_mul₀ (by positivity),
    div_mul_eq_mul_div,one_le_div (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hh ha.le]

namespace Sizes

variable (u : Sizes a s h m)

include u

theorem word_half_cost (p : Layout m (wordRadius a h) (horizon a s) x)
    (hj : 4096 ≤ J) (hm : 16*J ≤ m) :
    (a.val * stepRadius (wordRadius a h / 2) J)⁻¹ ≤ 2048*(J:ℝ)/h := by
  refine (half_step_inverse a hj (p.large_step hj hm).2).trans
    ((mul_le_mul_of_nonneg_left u.word_inverse (by positivity)).trans_eq ?_)
  ring

theorem pair_half_cost {x : Fin 2 → Site} (p : Layout m (pairRadius a h x) (horizon a s) x)
    (hj : 4096 ≤ J) (hm : 16*J ≤ m) :
    (a.val * stepRadius (pairRadius a h x / 2) J)⁻¹ ≤ 2048 * (J:ℝ) / h * Singular.cost a x := by
  refine (half_step_inverse a hj (p.large_step hj hm).2).trans
    ((mul_le_mul_of_nonneg_left (u.pair_inverse p) (by positivity)).trans_eq ?_)
  ring

end Sizes

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Cover
