module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Control.Insert
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Control.Basic

/-! The two marked vertical legs have the same sign on the second
sheet. New positive legs belong to the other vertical field. For
original legs, keep their sheet indices until the pair is bounded. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica

open NonGaussian.Bridge
open Collision.Group (total total_add total_single)

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] {g : Graph I E}
    {v w : I → ℝ} {hv : 0 ≤ v} {hw : 0 ≤ w} {R : Units I} {L u : ℝ}
    {p n s t : I → ℕ} {d : ℕ} {i j : I}

private theorem Control.repeated_bound (h : Control g v w hv hw R L u)
    (hf : R.Fits v w d p n s t) (hi : w i ≠ 0) (hj : w j ≠ 0)
    {n' t' : I → ℕ} (hn : n' ≤ n) (ht : total t' ≤ total t + 2)
    (hs : ∀ k, t' k ≠ 0 → t k ≠ 0 ∨ v k ≠ 0) :
    Truncate.repeatedTerm g v w i j p n' s t' ≤
      budget g v w d * R.b i * R.b j * R.value p n' s t' := by
  have hc (x y : Bool × I) (hx : sheets p t' x ≠ 0)
      (hy : sheets n' (s + Pi.single i 1 + Pi.single j 1) y ≠ 0) :
      response (double g (v+w) (add_nonneg hv hw)) 1 x y ≤ R.a x.2 * R.b y.2 := by
    have hp : sheets p t x ≠ 0 ∨ v x.2 ≠ 0 := by
      rcases x with ⟨(_|_),k⟩
      · exact hs k hx
      exact .inl hx
    have hq : sheets n s y ≠ 0 ∨ w y.2 ≠ 0 := by
      rcases y with ⟨(_|_),k⟩
      · change (s + Pi.single i 1 + Pi.single j 1 : I → ℕ) k ≠ 0 at hy
        change s k ≠ 0 ∨ w k ≠ 0
        rcases support_single hy with h₁ | h₁
        · exact (support_single h₁).imp_right fun (he : k = i) => he.symm ▸ hi
        exact .inr (h₁.symm ▸ hj)
      exact .inl (support (i := k) hn hy)
    have ha (he : R.H x.2 y.2 = 1) := (h.both x y).trans_eq
      (show R.a x.2 * R.b y.2 * R.H x.2 y.2 = R.a x.2 * R.b y.2 by rw [he,mul_one])
    rcases hp with hx' | hx' <;> rcases hq with hy' | hy'
    · exact h.at_both hf hx' hy'
    · exact ha (hf.source _ _ (support_sheets hx') (.inr hy'))
    · exact ha (hf.target _ _ (.inl hx') (support_sheets hy'))
    exact ha (h.apart _ _ hx' hy')
  have hb := Weight.counted_le g (v+w) (add_nonneg hv hw)
    (fun x => R.a x.2) (fun y => R.b y.2) (fun x => R.ha x.2) (fun y => R.hb y.2)
    p n' (s + Pi.single i 1 + Pi.single j 1) t' hc
  have hd : total p + total t' ≤ d + 2 := by
    have := hf.pos
    omega
  have hb' : mass g (v+w) * ((total p + total t').factorial : ℝ) ≤ budget g v w d :=
    mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.factorial_le hd)) (mass_pos g _).le
  refine hb.trans ((mul_le_mul_of_nonneg_right hb'
    (R.value_nonneg p n' (s + Pi.single i 1 + Pi.single j 1) t')).trans_eq ?_)
  rw [R.value_add_s,R.value_add_s]
  ac_rfl

theorem Control.repeatedTerm (h : Control g v w hv hw R L u)
    (hf : R.Fits v w d p n s t) (hi : w i ≠ 0) (hj : w j ≠ 0) :
    R.Repeated v p n s t (Truncate.repeatedTerm g v w i j)
      (budget g v w d * R.b i * R.b j) where
  plain n' hn := h.repeated_bound hf hi hj hn (by omega) (fun _ hx => .inl hx)
  plus n' k hn hk := by
    rw [mul_assoc _ (R.value p n' s t),← R.value_add_t]
    refine h.repeated_bound hf hi hj hn ?_ ?_
    · rw [total_add,total_single]
      omega
    intro x hx
    exact (support_single hx).imp_right fun (he : x = k) => he.symm ▸ hk
  pair n' k m hn hk hm := by
    rw [mul_assoc _ (R.value p n' s t),← R.value_add_t,
      mul_assoc _ (R.value p n' s _),← R.value_add_t]
    refine h.repeated_bound hf hi hj hn ?_ ?_
    · rw [total_add,total_add,total_single,total_single]
    intro x hx
    rcases support_single hx with h₁ | h₁
    · exact (support_single h₁).imp_right fun (he : x = k) => he.symm ▸ hk
    exact .inr (h₁.symm ▸ hm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica
