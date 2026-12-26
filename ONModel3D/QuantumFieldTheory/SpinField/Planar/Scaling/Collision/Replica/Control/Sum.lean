module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Control.Basic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Control.Insert
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Control.Cut
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Control.Flip
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Control.Marked
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Control.Opposite
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Control.Repeat
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Control.Separate

/-! The two marked sites of the new ring pay two powers of its row
bound, uniformly in the number of sites. No square of a short edge
has to be summed. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Control

open NonGaussian.Bridge
open Truncate (Table pairs)

variable {I E : Type} [Fintype I] [Fintype E] {g : Graph I E}
    {v w : I → ℝ} {hv : 0 ≤ v} {hw : 0 ≤ w} {R : Units I} {L u : ℝ}
    {d : ℕ} {p n s t : I → ℕ}

theorem budget_nonneg (g : Graph I E) (v w : I → ℝ) (d : ℕ) :
    0 ≤ budget g v w d := mul_nonneg (mass_pos g _).le (Nat.cast_nonneg _)

private theorem sum_pair (h : Control g v w hv hw R L u) (F : I → I → Table I)
    {c : ℝ} (hc : 0 ≤ c)
    (hF : ∀ i j, w i ≠ 0 → w j ≠ 0 → F i j p n s t ≤
      c * R.a i * R.b i * R.a j * R.b j * R.H i j) :
    pairs w F p n s t ≤ c * u ^ 2 := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h.inner.sum_le hw) hc)
  simp only [pairs, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  by_cases hi : w i = 0
  · simp [Units.rate, hi]
  by_cases hj : w j = 0
  · simp [Units.rate, hj]
  refine (mul_le_mul_of_nonneg_left (hF i j hi hj) (mul_nonneg (hw i) (hw j))).trans_eq ?_
  unfold Units.rate
  ac_rfl

variable [DecidableEq I]

private theorem sum_opposite (h : Control g v w hv hw R L u) (hf : R.Fits v w d p n s t)
    (F : I → I → Table I) (hF : ∀ i j, w i ≠ 0 → w j ≠ 0 →
      R.Opposite v p n s t (F i j) (budget g v w d * R.a i * R.b j * R.H i j)) :
    pairs w (fun i j => Truncate.cutP g v i (Truncate.cutN g v j (F i j))) p n s t ≤
      budget g v w d * R.value p n s t * ((d : ℝ)+L)^2 * u^2 := by
  have hb := budget_nonneg g v w d
  refine h.sum_pair _ (mul_nonneg (mul_nonneg hb (R.value_nonneg ..)) (sq_nonneg _))
    fun i j hi hj => ?_
  have hc := mul_nonneg (mul_nonneg (mul_nonneg hb (R.ha i)) (R.hb j)) (R.nonneg i j)
  exact (h.cut_opposite hf hi hj hc (hF i j hi hj)).trans_eq (by ac_rfl)

private theorem sum_repeated (h : Control g v w hv hw R L u) (hf : R.Fits v w d p n s t) :
    Truncate.repeated g v w p n s t ≤
      budget g v w d * R.value p n s t * ((d : ℝ)+L)^2 * u^2 := by
  have hb := budget_nonneg g v w d
  have hc := mul_nonneg (mul_nonneg hb (R.value_nonneg p n s t)) (sq_nonneg ((d:ℝ)+L))
  unfold Truncate.repeated
  refine h.sum_pair _ hc fun i j hi hj => ?_
  refine le_trans ?_ (le_mul_of_one_le_right (mul_nonneg (mul_nonneg (mul_nonneg
    (mul_nonneg hc (R.ha i)) (R.hb i)) (R.ha j)) (R.hb j)) (R.one i j))
  have h₀ := mul_nonneg (mul_nonneg hb (R.hb i)) (R.hb j)
  exact (h.cut_repeated hf hi hj h₀ (h.repeatedTerm hf hi hj)).trans_eq (by ac_rfl)

private theorem sum_marked (h : Control g v w hv hw R L u) (hf : R.Fits v w d p n s t) :
    Truncate.marked g v w hv hw p n s t ≤
      budget g v w d * R.value p n s t * ((d : ℝ)+L+1) * u^2 := by
  have hc := add_nonneg (add_nonneg (Nat.cast_nonneg d) (h.outer.nonneg hv)) zero_le_one
  unfold Truncate.marked
  refine h.sum_pair _ (mul_nonneg (mul_nonneg (budget_nonneg ..) (R.value_nonneg ..)) hc)
    fun i j hi hj => ?_
  exact (h.markedTerm hf hi hj).trans_eq (by ac_rfl)

theorem cost (h : Control g v w hv hw R L u) (hf : R.Fits v w d p n s t) :
    Truncate.cost g v w hv hw p n s t ≤
      budget g v w d * R.value p n s t * (3*((d : ℝ)+L)^2 + (d+L) + 2) * u^2 := by
  have ho := h.sum_opposite hf (Truncate.oppositeTerm g v w) (fun _ _ => h.oppositeTerm hf)
  have hf' := h.sum_opposite hf (Truncate.flippedTerm g v w hv hw) (fun _ _ => h.flippedTerm hf)
  refine (add_le_add (add_le_add (add_le_add (add_le_add ho (h.sum_repeated hf)) hf')
    (h.sum_marked hf)) (h.separated hf)).trans_eq ?_
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Control
