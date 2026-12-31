module

public import ONModel3D.StatisticalMechanics.Cylinder.Resistance.Cost.Price
import Mathlib.Tactic

/-! When the field term dominates, the two endpoint masses pay for
the central difference. In the other case a path pays up to its first
exit and a good shell pays for the remaining displacement. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Resistance.Geometry

open FixedCenter.Large.Spectrum (step)

def factor (B F G : ℝ) := 2*(B+B) + 2*(F+G) + 1 + 3*G

theorem factor_pos {B F G : ℝ} (hb : 0 ≤ B) (hf : 0 ≤ F) (hg : 0 ≤ G) :
    0 < factor B F G := by unfold factor; positivity

variable {m u v z h B F G L : ℝ}

private theorem split_sq (h₁ : (m * (u-v))^2 ≤ F*L) (h₂ : (m * (v-z))^2 ≤ G*L) :
    (m * (u-z))^2 ≤ 2*(F+G)*L := by
  linear_combination 2*h₁ + 2*h₂ + sq_nonneg (m*(u-v)-m*(v-z))

private theorem small (hb : 0 ≤ B) (hm : 0 ≤ m) (hm' : m ≤ 1)
    (hi : h*m*u^2 ≤ L) (hp : h*z^2 ≤ L) (hx : m ≤ B*h) :
    (m * (u-z))^2 ≤ 2*(B+B)*L := by
  refine split_sq (v := 0) ?_ ?_
  · rw [sub_zero,mul_pow,sq m]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hx hm) (sq_nonneg _)).trans ?_
    rw [mul_assoc B h, mul_assoc B]
    exact mul_le_mul_of_nonneg_left hi hb
  rw [zero_sub,mul_pow,neg_sq,sq m]
  refine (mul_le_mul_of_nonneg_right ((mul_le_of_le_one_right hm hm').trans hx)
    (sq_nonneg _)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hp hb

theorem charge_le {W D : ℝ} (hm : 0 ≤ m) (hx : m ≤ B * W)
    (hd : W^2 * (u-v)^2 ≤ D * L) :
    (m * (u-v))^2 ≤ B^2 * D * L := by
  rw [mul_pow]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hm hx 2) (sq_nonneg _)).trans ?_
  rw [mul_pow,mul_assoc,mul_assoc]
  exact mul_le_mul_of_nonneg_left hd (sq_nonneg _)

variable {T : Type} [AddCommGroup T]

theorem compare (p : Site →+ T) (m : T → ℝ) (P : T → T) (w : T → ℝ) (i : T)
    (hb : 0 ≤ B) (hf : 0 ≤ F) (hg : 0 ≤ G) (hl : 0 ≤ L)
    (hm : 0 ≤ m i) (hm' : m i ≤ 1) (hi : h*m i*(w i)^2 ≤ L)
    (hp : h*(w (P i))^2 ≤ L)
    (hj : ∀ j : Fin 3, (w (P i) - w (P (i + step p j)))^2 ≤ G*L)
    (he : m i ≤ B*h ∨ ∃ y : T, (m i * (w i-w y))^2 ≤ F*L ∧
      (w y - w (P i))^2 ≤ G*L) :
    Cost.price h p m P w i ≤ factor B F G * L := by
  have hc : (m i * (w i-w (P i)))^2 ≤ (2*(B+B) + 2*(F+G))*L := by
    rw [add_mul]
    rcases he with h₁ | ⟨y,h₁,h₂⟩
    · exact (small hb hm hm' hi hp h₁).trans (le_add_of_nonneg_right (by positivity))
    refine (split_sq h₁ ?_).trans (le_add_of_nonneg_left (by positivity))
    rw [mul_pow]
    exact (mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ hm hm')).trans h₂
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hj j)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hsum
  refine (add_le_add (add_le_add hc hp) hsum).trans_eq ?_
  unfold factor
  push_cast
  ring

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Resistance.Geometry
end
