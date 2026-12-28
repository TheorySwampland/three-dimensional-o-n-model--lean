module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Cut.Word
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Arrival.Cut

/-! Splitting a complete arm at its first exit, with a full continuation word. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Cut

open MeasureTheory NonGaussian Bridge Bridge.Chain
open scoped ENNReal Classical

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
    (g : Bridge.Graph I E) {F : Reading I}

variable {D : I → Prop} {a b z : I} {u v : List I}

omit [Fintype I] in
theorem prefix_eq (hu : ∀ i ∈ u, D i) (hz : ¬ D z) (a : I) :
    Cut.prefix g D a z u = bare g a z (u++[z]) := by
  by_cases h : bare g a z (u++[z]) = 0
  · simp [Cut.prefix,h]
  exact ite_eq_left ⟨head_of_bare g h,hu,hz⟩

omit [Fintype I] in
theorem first_of_prefix (h : Cut.prefix g D a z u ≠ 0) :
    First D a (u,z) := by
  by_contra hn
  exact h (ite_eq_right hn)

omit [Fintype I] [DecidableEq I] in
theorem parts (hu : ∀ i ∈ u, D i) (hz : ¬ D z) (v : List I) :
    (u ++ z :: v).takeWhile (fun i => decide (D i)) = u ∧
      (u ++ z :: v).dropWhile (fun i => decide (D i)) = z :: v := by
  induction u with
  | nil => simp [hz]
  | cons i u ih =>
    obtain ⟨hi,hu⟩ := List.forall_mem_cons.mp hu
    obtain ⟨h₁,h₂⟩ := ih hu
    simp [hi,h₁,h₂]

omit [Fintype I] in
theorem parts_of_nonzero (hu : Cut.prefix g D a z u ≠ 0) (hv : bare g z b v ≠ 0) :
    (u ++ v).takeWhile (fun i => decide (D i)) = u ∧
      (u ++ v).dropWhile (fun i => decide (D i)) = v := by
  have h := first_of_prefix g hu
  have he := head_of_bare g hv
  cases v with
  | nil => contradiction
  | cons i v =>
    have hi : i = z := Option.some.inj he
    subst i
    exact parts h.2.1 h.2.2 v

/-- Restrict a word to those reaching the exit, then split at the
unique first such site. The continuation is again a complete word. -/
theorem decompose_hit (D : I → Prop) (a b : I) (H : Kernel I) :
    (∑' e : Flight I, ∑' v, H (e.1++v) * Cut.prefix g D a e.2 e.1 * bare g e.2 b v) =
      ∑' w, if Height.First (fun i => ¬D i) (fun _ => True) w then H w * bare g a b w else 0 := by
  let hit := fun i => ¬D i
  let J (e : Flight I) := ∑' v, H (e.1++v) * Cut.prefix g D a e.2 e.1 * bare g e.2 b v
  let K : Kernel I := fun w => if Height.First hit (fun _ => True) w then
    H w * bare g a b w else 0
  have hs : (∑' e, J e) = ∑' p : Bridge.Cut hit (fun _ => True), J p.val := by
    refine (tsum_subtype_eq_of_support_subset (s := {e : Flight I |
      hit e.2 ∧ (∀ x ∈ e.1, ¬ hit x) ∧ ∀ x ∈ e.1, True}) ?_).symm
    intro e he
    have hn : Cut.prefix g D a e.2 e.1 ≠ 0 := by
      intro h
      exact he (by simp [J,h])
    have ht := first_of_prefix g hn
    exact ⟨ht.2.2,fun x hx hh => hh (ht.2.1 x hx),fun _ _ => trivial⟩
  have hk : ∀ w, K w ≠ 0 → Height.First hit (fun _ => True) w := by
    intro w hw
    by_contra h
    exact hw (ite_eq_right h)
  refine hs.trans (Eq.trans ?_ (Bridge.Cut.supported K hk).symm)
  refine tsum_congr fun p => ?_
  unfold J
  rw [tsum_start g p.val.2 b _ (fun v hv => by rw [hv,mul_zero])]
  have hd : ∀ x ∈ p.val.1, D x := fun x hx => not_not.mp (p.property.2.1 x hx)
  refine tsum_congr fun v => ?_
  unfold K
  rw [ite_eq_left (p.valid v),Bridge.Cut.word,
    prefix_eq g hd (show ¬D p.val.2 from p.property.1),
    bare_join g a b p.val.2 p.val.1 v,mul_assoc]

theorem decompose (D : I → Prop) (a b : I) (hb : ¬D b) (H : Kernel I) :
    (∑' w, H w * bare g a b w) =
      ∑' e : Flight I, ∑' v, H (e.1++v) * Cut.prefix g D a e.2 e.1 * bare g e.2 b v := by
  rw [decompose_hit]
  refine tsum_congr fun w => ?_
  by_cases he : bare g a b w = 0
  · simp [he]
  have hm : b ∈ w := by
    have hl := last_of_bare g he
    cases w with
    | nil => contradiction
    | cons i w =>
      rw [finish_last] at hl
      exact (Option.some.inj hl) ▸ finish_mem i w
  rw [ite_eq_left (Height.first_of_forall hm hb (fun _ _ => trivial))]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Cut
end
