module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Control.Insert
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Control.Cut.One
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Control.Basic

/-! For opposite cuts the two new legs can pair directly. Sum that
short edge before charging the first endpoint. For repeated cuts their
charges agree, so the ordinary total suffices twice. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Control

open NonGaussian.Bridge
open Truncate (Table cutP cutN)

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
    {g : Graph I E} {v w : I → ℝ} {hv : 0 ≤ v} {hw : 0 ≤ w}
    {R : Units I} {L u : ℝ} {d : ℕ} {p n s t : I → ℕ}

theorem cut_positive (h : Control g v w hv hw R L u) (hf : R.Fits v w d p n s t)
    {i : I} (hi : w i ≠ 0) {F : Table I} {c : ℝ} (hc : 0 ≤ c)
    (hx : ∀ p', p' ≤ p → F p' n s t ≤ c * R.value p' n s t)
    (hy : ∀ k, v k ≠ 0 → F p n (s + Pi.single k 1) t ≤ c * R.value p n s t * R.b k) :
    cutP g v i F p n s t ≤ c * R.value p n s t * R.b i * ((d : ℝ) + L) := by
  have hx' (p') (hp : p' ≤ p) : F p' n s t ≤ c * R.swap.value n p' t s := by
    rw [R.value_swap]
    exact hx p' hp
  have hy' (k) (hk : v k ≠ 0) :
      F p n (s + Pi.single k 1) t ≤ c * R.swap.value n p t s * R.swap.a k := by
    rw [R.value_swap]
    exact hy k hk
  have he := h.swap.cut_negative hf.swap hi (F := fun n p t s => F p n s t) hc hx' hy'
  rw [R.value_swap] at he
  exact he

theorem cut_opposite (h : Control g v w hv hw R L u) (hf : R.Fits v w d p n s t)
    {i j : I} (hi : w i ≠ 0) (hj : w j ≠ 0) {F : Table I} {c : ℝ}
    (hc : 0 ≤ c) (hF : R.Opposite v p n s t F c) :
    cutP g v i (cutN g v j F) p n s t ≤
      c * R.value p n s t * R.b i * R.a j * ((d : ℝ) + L) ^ 2 := by
  have hC := mul_nonneg (mul_nonneg hc (R.ha j))
    (add_nonneg (Nat.cast_nonneg d) (h.outer.nonneg hv))
  refine (h.cut_positive hf hi hC ?_ ?_).trans_eq (by rw [sq]; ac_rfl)
  · intro p' hp
    refine (h.cut_negative (hf.reduce hp le_rfl) hj (F := F) hc ?_ ?_).trans_eq (by ac_rfl)
    · exact fun n' hn => hF.plain p' n' hp hn
    · exact fun k hk => hF.plus p' n k hp le_rfl hk
  · intro x hx
    change cutN g v j (fun p n s t => F p n (s + Pi.single x 1) t) p n s t ≤ _
    refine (h.cut_negative_row hf hj (F := fun p n s t => F p n (s + Pi.single x 1) t)
      (mul_nonneg hc (R.hb x)) (H := fun k => R.H k x)
      (fun k => R.nonneg k x) (h.outer.left x hx) ?_ ?_).trans_eq (by ac_rfl)
    · intro n' hn
      exact (hF.minus p n' x le_rfl hn hx).trans_eq (by ac_rfl)
    · intro k hk
      exact (hF.pair p n x k le_rfl le_rfl hx hk).trans_eq (by ac_rfl)

theorem cut_repeated (h : Control g v w hv hw R L u) (hf : R.Fits v w d p n s t)
    {i j : I} (hi : w i ≠ 0) (hj : w j ≠ 0) {F : Table I} {c : ℝ}
    (hc : 0 ≤ c) (hF : R.Repeated v p n s t F c) :
    cutN g v i (cutN g v j F) p n s t ≤
      c * R.value p n s t * R.a i * R.a j * ((d : ℝ) + L) ^ 2 := by
  have hC := mul_nonneg (mul_nonneg hc (R.ha j))
    (add_nonneg (Nat.cast_nonneg d) (h.outer.nonneg hv))
  refine (h.cut_negative hf hi hC ?_ ?_).trans_eq (by rw [sq]; ac_rfl)
  · intro n' hn
    refine (h.cut_negative (hf.reduce le_rfl hn) hj (F := F) hc ?_ ?_).trans_eq (by ac_rfl)
    · exact fun n'' hn' => hF.plain n'' (hn'.trans hn)
    · exact fun k hk => hF.plus n' k hn hk
  · intro x hx
    have he : cutN g v j F p n s (t + Pi.single x 1) =
        cutN g v j (fun p n s t => F p n s (t + Pi.single x 1)) p n s t := by
      simp only [Truncate.cutN, add_right_comm t (Pi.single x 1)]
    rw [he]
    refine (h.cut_negative hf hj (F := fun p n s t => F p n s (t + Pi.single x 1))
      (mul_nonneg hc (R.ha x)) ?_ ?_).trans_eq (by ac_rfl)
    · intro n' hn
      exact (hF.plus n' x hn hx).trans_eq (by ac_rfl)
    · intro k hk
      exact (hF.pair n k x le_rfl hk hx).trans_eq (by ac_rfl)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Control
