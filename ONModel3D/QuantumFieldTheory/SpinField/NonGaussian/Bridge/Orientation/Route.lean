module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Orientation.Linear

/-! Support of the open-trail integral. A step removes the selected
numbered bond in its original position. The order of the surviving
bonds is preserved, including after returns to an earlier vertex. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Orientation

variable {I : Type}

/-- Delete precisely one incident bond, traversed in either direction. -/
inductive BondStep : List (I × I) → I → I → List (I × I) → Prop
  | forward (a x : I) (w) : BondStep ((a,x)::w) a x w
  | backward (a x : I) (w) : BondStep ((x,a)::w) a x w
  | keep (e : I × I) {l a x w} : BondStep l a x w → BondStep (e::l) a x (e::w)

/-- An ordered trajectory from `a` to `b`, together with the unused bonds. -/
inductive Route : List (I × I) → I → I → List I → List (I × I) → Prop
  | stop (l) (a : I) : Route l a a [a] l
  | next {l a x w b t s} : BondStep l a x w → Route w x b t s → Route l a b (a::t) s

variable {l w s : List (I × I)} {a b x : I} {t : List I}

theorem BondStep.length_eq (h : BondStep l a x w) : w.length + 1 = l.length := by
  induction h with
  | forward | backward => rfl
  | keep _ _ ih => exact congrArg Nat.succ ih

theorem BondStep.sublist (h : BondStep l a x w) : w.Sublist l := by
  induction h with
  | forward | backward => exact List.sublist_cons_of_sublist _ (List.Sublist.refl _)
  | keep e _ ih => exact ih.cons_cons e

theorem Route.length_eq (h : Route l a b t s) : t.length + s.length = l.length + 1 := by
  induction h with
  | stop => simp [add_comm]
  | next e _ ih =>
    rw [List.length_cons,Nat.succ_add,ih,e.length_eq]

theorem Route.sublist (h : Route l a b t s) : s.Sublist l := by
  induction h with
  | stop => exact List.Sublist.refl _
  | next e _ ih => exact ih.trans e.sublist

theorem Route.start (h : Route l a b t s) : t.head? = some a := by
  cases h <;> rfl

theorem Route.finish (h : Route l a b t s) : t.getLast? = some b := by
  induction h with
  | stop => rfl
  | next _ _ ih => exact List.mem_getLast?_cons ih

variable [DecidableEq I]

theorem BondStep.degree_eq (h : BondStep l a x w) (v : I) :
    degree v l = degree v w + leg v a + leg v x := by
  induction h with
  | forward => rfl
  | backward => rw [degree,add_right_comm]
  | keep e _ ih =>
    obtain ⟨u,y⟩ := e
    rw [degree,degree,ih]
    ac_rfl

/-- At every site a visit consumes exactly one pair of half-edges.
Each external label supplies one of those half-edges. -/
theorem Route.degree_eq (h : Route l a b t s) (v : I) :
    degree v l + leg v a + leg v b = degree v s + 2 * (t.count v : ℝ) := by
  have hc (y : I) (r : List I) : ((y::r).count v : ℝ) = (r.count v : ℝ) + leg v y := by
    rw [List.count_cons,Nat.cast_add]
    by_cases he : y = v <;> simp [leg,he]
  induction h with
  | stop =>
    rw [hc,List.count_nil,Nat.cast_zero]
    ring
  | next e _ ih =>
    rw [hc,e.degree_eq]
    linear_combination ih

theorem depart_mono_of_step {f g : I → List (I × I) → ℝ} (a : I) (l : List (I × I))
    (hf : ∀ x w, BondStep l a x w → f x w ≤ g x w) :
    depart a l f ≤ depart a l g := by
  induction l generalizing f g with
  | nil => exact le_rfl
  | cons e l ih =>
    obtain ⟨u,v⟩ := e
    rw [depart,depart]
    refine add_le_add (add_le_add ?_ ?_) (ih (fun x w hw => hf x _ (.keep _ hw)))
    · by_cases hu : u = a
      · subst u
        exact mul_le_mul_of_nonneg_left (hf _ _ (.forward _ _ _)) (leg_nonneg _ _)
      · simp [leg,hu]
    · by_cases hv : v = a
      · subst v
        exact mul_le_mul_of_nonneg_left (hf _ _ (.backward _ _ _)) (leg_nonneg _ _)
      · simp [leg,hv]

theorem draw_mono_of_route (l : List (I × I)) (a b : I) {F G : List I → List (I × I) → ℝ}
    (h : ∀ t s, Route l a b t s → F t s ≤ G t s) : draw l a b F ≤ draw l a b G := by
  induction l using (measure (fun w : List (I × I) => w.length)).wf.induction
      generalizing a F G with
  | h l ih =>
    apply le_of_mul_le_mul_left _ (slots_pos l a b)
    rw [draw_step,draw_step]
    refine add_le_add ?_ (depart_mono_of_step a l fun x w he =>
      ih w (Nat.lt_of_succ_le he.length_eq.le) x fun t s hr => h _ _ (.next he hr))
    by_cases hb : b = a
    · subst b
      exact mul_le_mul_of_nonneg_left (h _ _ (.stop l a))
        (mul_nonneg zero_le_two (leg_nonneg _ _))
    · simp [leg,hb]

theorem draw_congr (l : List (I × I)) (a b : I) {F G : List I → List (I × I) → ℝ}
    (h : ∀ t s, Route l a b t s → F t s = G t s) : draw l a b F = draw l a b G :=
  le_antisymm (draw_mono_of_route l a b fun t s hr => (h t s hr).le)
    (draw_mono_of_route l a b fun t s hr => (h t s hr).ge)

variable [Fintype I]

theorem trail_mono_of_route (l : List (I × I)) (a b : I) {f g : List I → ℝ}
    (h : ∀ t s, Route l a b t s → f t ≤ g t) : trail l a b f ≤ trail l a b g :=
  draw_mono_of_route l a b fun t s hr =>
    mul_le_mul_of_nonneg_left (h t s hr) (orient_nonneg s 1)

theorem trail_congr (l : List (I × I)) (a b : I) {f g : List I → ℝ}
    (h : ∀ t s, Route l a b t s → f t = g t) : trail l a b f = trail l a b g :=
  draw_congr l a b fun t s hr => congrArg (orient s 1 * ·) (h t s hr)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Orientation
end
