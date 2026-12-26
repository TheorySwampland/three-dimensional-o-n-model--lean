module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Control.Marked.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Control.Marked.Shift
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Control.Basic
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Control.Cut

/-! Charge the cut to the original word or to the outer field, unless
the cut hits the previously inserted mark. Only the direct hit needs the
short-edge factor between the two marked sites. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Control

open NonGaussian.Bridge

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
    {g : Graph I E} {v w : I → ℝ} {hv : 0 ≤ v} {hw : 0 ≤ w}
    {R : Units I} {L u : ℝ} {d : ℕ} {p n s t : I → ℕ}

theorem markedTerm (h : Control g v w hv hw R L u) (hf : R.Fits v w d p n s t)
    {i j : I} (hi : w i ≠ 0) (hj : w j ≠ 0) :
    Truncate.cutP g v j (Truncate.markedTerm g v w hv hw j)
      (p + Pi.single i 1) n (s + Pi.single i 1) t ≤
      budget g v w d * R.value p n s t * R.a i * R.b i * R.a j * R.b j *
        R.H i j * ((d : ℝ) + L + 1) := by
  have hb : 0 ≤ budget g v w d :=
    mul_nonneg (mass_pos g _).le (Nat.cast_nonneg _)
  have hc := mul_nonneg (mul_nonneg (mul_nonneg hb (R.ha i)) (R.hb i)) (R.ha j)
  have hs (x : I) (hx : (s + Pi.single i 1 : I → ℕ) x ≠ 0) :
      s x ≠ 0 ∨ x = i ∨ v x ≠ 0 := (support_single hx).imp_right Or.inl
  rw [Truncate.cutP_shift, mul_add _ ((d : ℝ) + L) 1, mul_one]
  refine add_le_add ?_ ?_
  · refine (h.cut_positive hf hj hc ?_ ?_).trans ?_
    · intro p' hp
      refine (h.marked_reading_le hf hi hj (add_le_add_left hp _) hs).trans_eq ?_
      rw [R.value_add_p, R.value_add_s]
      ac_rfl
    · intro k hk
      have hs' (x : I) (hx : (s + Pi.single k 1 + Pi.single i 1 : I → ℕ) x ≠ 0) :
          s x ≠ 0 ∨ x = i ∨ v x ≠ 0 := by
        rcases support_single hx with hx | hxi
        · exact (support_single hx).imp_right fun (he : x = k) => .inr (he.symm ▸ hk)
        · exact .inr (.inl hxi)
      refine (h.marked_reading_le hf hi hj le_rfl hs').trans_eq ?_
      rw [R.value_add_p, R.value_add_s, R.value_add_s]
      ac_rfl
    · have hn := mul_nonneg (mul_nonneg (mul_nonneg hc (R.value_nonneg p n s t)) (R.hb j))
        (add_nonneg (Nat.cast_nonneg d) (h.outer.nonneg hv))
      exact (le_mul_of_one_le_right hn (R.one i j)).trans_eq (by ac_rfl)
  · have hr := h.marked_reading_le hf hi hj (p' := p) (fun _ => Nat.le_add_right _ _) hs
    refine (mul_le_mul (h.base i j) hr (Star.reading_nonneg ..)
      (mul_nonneg (mul_nonneg (R.ha i) (R.hb j)) (R.nonneg i j))).trans_eq ?_
    rw [R.value_add_s]
    ac_rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Control
