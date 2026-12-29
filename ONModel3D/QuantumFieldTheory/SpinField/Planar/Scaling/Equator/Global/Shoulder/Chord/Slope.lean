module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Shoulder.Chord.Control
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Slopes of the two supporting lines share a common bound, even
on the intervals adjacent to the wall. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Shoulder.Chord

open Set

variable {f p : ℝ → ℝ} {d K L t M x y z : ℝ}

theorem Control.slope_le (h : Control f p d K L) (hK : 0 ≤ K) (hM : 0 ≤ M)
    (ht : 0 < t) (htd : t ≤ d) (hd : d ≤ L)
    (hx : x ∈ Icc (-d) d) (hy : y ∈ Icc (-d) d) (he : |x-y| = t/2)
    {A : ℝ} (ha : |A| ≤ M) : |Chord.slope f L t A x y| ≤ K+2*M+K := by
  have hl := htd.trans hd
  have hL := ht.trans_le hl
  have he' := (abs_sub_comm y x).trans he
  have hf := h.growth hK hy hx hL (B := 1) (by rw [he',one_mul]; linarith)
  rw [he',one_mul] at hf
  have hp : |A*((t/2)^2-t^2)/L| ≤ M*t := by
    rw [abs_div,abs_of_pos hL,abs_mul]
    refine (div_le_iff₀ hL).mpr ((mul_le_mul ha ?_ (abs_nonneg _) hM).trans_eq
      (mul_assoc M t L).symm)
    rw [abs_of_nonpos (by nlinarith only [sq_nonneg t] : (t/2)^2-t^2 ≤ 0)]
    linarith only [sq_nonneg t,mul_le_mul_of_nonneg_left hl ht.le]
  rw [Chord.slope,abs_div,he',div_le_iff₀ (half_pos ht)]
  rw [show f y+A*(t/2)^2/L-(f x+A*t^2/L) =
    f y-f x+A*((t/2)^2-t^2)/L by ring]
  exact (abs_add_le ..).trans ((add_le_add hf hp).trans_eq (by ring))
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Shoulder.Chord
end
