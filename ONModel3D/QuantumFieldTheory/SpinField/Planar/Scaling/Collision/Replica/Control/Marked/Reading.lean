module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Control.Insert
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Control.Basic

/-! The two added positive legs are on the center and the independent
leaf. The added negative mark is on the other leaf. Thus their possible
pairings use the center-to-leaf or the leaf-to-leaf bounds. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Control

open NonGaussian.Bridge
open Replica.Star (Node layers star)
open Collision.Group (total total_add total_single)

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
    {g : Graph I E} {v w : I → ℝ} {hv : 0 ≤ v} {hw : 0 ≤ w}
    {R : Units I} {L u : ℝ} {d : ℕ} {p n s t : I → ℕ}

private theorem marked_response (h : Control g v w hv hw R L u) (hf : R.Fits v w d p n s t)
    {i j : I} (hi : w i ≠ 0) (hj : w j ≠ 0)
    {p' s' : I → ℕ} (hp : p' ≤ p + Pi.single i 1)
    (hs : ∀ k, s' k ≠ 0 → s k ≠ 0 ∨ k = i ∨ v k ≠ 0)
    (x y : Node × I) (hx : layers p' t (Pi.single j 1) x ≠ 0) (hy : layers n s' 0 y ≠ 0) :
    response (star g v w hv hw) 1 x y ≤ R.a x.2 * R.b y.2 := by
  have hx' : layers p t 0 x ≠ 0 ∨ x = (none,i) ∨ x = (some false,j) := by
    rcases x with ⟨_ | (_ | _), k⟩
    · rcases support_single (support hp (show p' k ≠ 0 from hx)) with hk | rfl
      · exact .inl hk
      exact .inr (.inl rfl)
    · have hk : k = j := by_contra fun hn => hx (Pi.single_eq_of_ne hn _)
      exact .inr (.inr (by rw [hk]))
    · exact .inl hx
  have hy' : layers n s 0 y ≠ 0 ∨ y = (some true,i) ∨ v y.2 ≠ 0 := by
    rcases y with ⟨_ | (_ | _), k⟩
    · exact .inl hy
    · exact .inl hy
    · rcases hs k hy with hk | rfl | hk
      · exact .inl hk
      · exact .inr (.inl rfl)
      · exact .inr (.inr hk)
  have plain (he : R.H x.2 y.2 = 1) := (h.triple x y).trans_eq
    (show R.a x.2 * R.b y.2 * R.H x.2 y.2 = R.a x.2 * R.b y.2 by rw [he, mul_one])
  rcases hx' with hx' | hx'
  · rcases hy' with hy' | rfl | hy'
    · exact h.at_triple hf hx' hy'
    · exact plain (hf.source _ _ (support_layers hx') (.inr hi))
    · exact plain (hf.source _ _ (support_layers hx') (.inl hy'))
  have hxw : w x.2 ≠ 0 := by
    rcases hx' with rfl | rfl
    · exact hi
    · exact hj
  rcases hy' with hy' | rfl | hy'
  · exact plain (hf.target _ _ (.inr hxw) (support_layers hy'))
  · rcases hx' with rfl | rfl
    · exact h.leaf i hi
    · exact h.sibling i j hi hj
  · exact plain (h.reverse _ _ hxw hy')

theorem marked_reading_le (h : Control g v w hv hw R L u) (hf : R.Fits v w d p n s t)
    {i j : I} (hi : w i ≠ 0) (hj : w j ≠ 0)
    {p' s' : I → ℕ} (hp : p' ≤ p + Pi.single i 1)
    (hs : ∀ k, s' k ≠ 0 → s k ≠ 0 ∨ k = i ∨ v k ≠ 0) :
    Truncate.markedTerm g v w hv hw j p' n s' t ≤
      budget g v w d * R.value p' n s' t * R.a j := by
  have hr := Weight.reading_le g v w hv hw (fun x => R.a x.2) (fun x => R.b x.2)
    (fun x => R.ha x.2) (fun x => R.hb x.2) p' n s' t 0 (Pi.single j 1)
    (h.marked_response hf hi hj hp hs)
  simp only [total_single, Weight.prod_zero, Weight.prod_single, mul_one] at hr
  have ht := total_mono hp
  rw [total_add, total_single] at ht
  have hd : total p' + total t + 1 ≤ d + 2 := by have := hf.pos; omega
  have hb : mass g (v+w) * ((total p' + total t + 1).factorial : ℝ) ≤ budget g v w d :=
    mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.factorial_le hd)) (mass_pos g _).le
  rw [mul_assoc]
  exact hr.trans (mul_le_mul_of_nonneg_right hb (mul_nonneg (R.value_nonneg ..) (R.ha j)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Control
