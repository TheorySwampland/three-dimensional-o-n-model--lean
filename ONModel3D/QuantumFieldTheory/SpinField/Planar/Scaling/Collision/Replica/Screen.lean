module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Screen.List
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Screen.Frame

/-! Divide by the vacuum of the single ring being removed. There is no
restriction on the signs of any other field. In particular, the right
hand side retains only its positive comparison mass. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica

open NonGaussian.Bridge

variable {I E : Type} [Fintype I] [Fintype E] {g : Graph I E}
    {v w a b : I → ℝ} {L u : ℝ} {S : I → I → Prop} {P N : List (Bool × I)}

theorem mass_abs_eq (g : Graph I E) (hw : 0 ≤ w ∨ w ≤ 0) : mass g |w| = mass g w := by
  rcases hw with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h, mass_neg]

namespace Chain

theorem loss_nonneg (d : ℕ) (hL : 0 ≤ L) (u : ℝ) : 0 ≤ loss d L u :=
  mul_nonneg (mul_nonneg (Real.exp_pos _).le (price_nonneg d (by positivity))) (sq_nonneg _)

theorem Schedule.normalized (h : Schedule g |v| |w| a b L u S)
    (hw : 0 ≤ w ∨ w ≤ 0) (he : Allowed (|v|+|w|) S P N)
    {d : ℕ} (hp : P.length ≤ d) (hn : N.length ≤ d) :
    |Replica.physical g (v+w) P N / mass g w - linear g v w P N| ≤
      mass g |v| * loss d L u * Probe.load a b P N := by
  have hm := mass_pos g w
  have ht := h.vacuum (abs_nonneg v) (abs_nonneg w)
  rw [mass_abs_eq g hw] at ht
  have hs : 0 ≤ Probe.load a b P N := mul_nonneg
    (List.prod_nonneg fun x hx => by
      obtain ⟨y,_,rfl⟩ := List.mem_map.mp hx
      exact (h.scale.ha y.2).le)
    (List.prod_nonneg fun x hx => by
      obtain ⟨y,_,rfl⟩ := List.mem_map.mp hx
      exact (h.scale.hb y.2).le)
  have hr := price_nonneg d (mul_nonneg (by norm_num : (0:ℝ) ≤ 3) h.outer.nonneg)
  rw [div_sub' hm.ne',abs_div,abs_of_pos hm,div_le_iff₀ hm]
  refine (h.physical he hp hn).trans ((mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ht hr) (sq_nonneg _)) hs).trans_eq ?_)
  unfold loss
  ac_rfl

end Chain
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica
