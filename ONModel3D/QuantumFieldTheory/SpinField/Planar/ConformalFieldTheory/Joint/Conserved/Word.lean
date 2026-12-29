module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint.Conserved.Rule

/-! # Reordering and expanding mixed words

Permutation symmetry brings any insertion to the first position. An
induction on the number of labels outside a chosen class then replaces
currents or stress tensors one at a time. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint.Conserved

open Critical.Interaction hiding radius
open Critical QFTInfra.CFT QFTInfra.Foundation QFTInfra.Field.CorrelationFunction
open Filter Function
open scoped Topology ContDiff


variable {Δ Bj Bt : ℝ} {P : Current.Mixed} {Q : ScalarStressKernel 2 (Fin 2)} {G : Mixed} {n : ℕ}

theorem cons_swap {α : Type*} (a b : α) (l : Fin n → α) :
    (Fin.cons a (Fin.cons b l : Fin (n+1) → α) : Fin (n+2) → α) ∘ Equiv.swap 0 1 =
      Fin.cons b (Fin.cons a l : Fin (n+1) → α) := by
  funext i
  refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun i => ?_) i) i
  · rw [comp_apply, Equiv.swap_apply_left]
    rfl
  · rw [comp_apply, Fin.succ_zero_eq_one, Equiv.swap_apply_right]
    rfl
  · rw [comp_apply, Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) (Fin.succ_succ_ne_one i)]
    rfl

/-- The cyclic permutation which brings the third position to the front. -/
def rotor (n : ℕ) : Equiv.Perm (Fin (n+3)) := Equiv.swap 1 2 * Equiv.swap 0 1

theorem rotor_zero : rotor n 0 = 2 := by
  rw [rotor, Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_left]

theorem rotor_symm : (rotor n).symm 2 = 0 := by
  rw [Equiv.symm_apply_eq, rotor_zero]

theorem cons_rotor {α : Type*} (a b c : α) (l : Fin n → α) :
    (Fin.cons a (Fin.cons b (Fin.cons c l : Fin (n+1) → α) : Fin (n+2) → α) :
      Fin (n+3) → α) ∘ rotor n =
      Fin.cons c (Fin.cons a (Fin.cons b l : Fin (n+1) → α) : Fin (n+2) → α) := by
  have h₀ : (0 : Fin (n+3)) ≠ 1 := (Fin.succ_ne_zero (0 : Fin (n+2))).symm
  have h₂ : (2 : Fin (n+3)) ≠ 0 := Fin.succ_ne_zero (1 : Fin (n+2))
  have h₃ : (2 : Fin (n+3)) ≠ 1 := Fin.succ_succ_ne_one (0 : Fin (n+1))
  funext i
  refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun i => Fin.cases ?_ (fun i => ?_) i) i) i
  · rw [comp_apply, rotor_zero]
    rfl
  · rw [comp_apply, Fin.succ_zero_eq_one, rotor, Equiv.Perm.mul_apply, Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne h₀ h₂.symm]
    rfl
  · have he : (Fin.succ (Fin.succ (0 : Fin (n+1)))) = (2 : Fin (n+3)) := rfl
    rw [comp_apply, he, rotor, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h₂ h₃,
      Equiv.swap_apply_right]
    rfl
  · have h₄ : i.succ.succ.succ ≠ (2 : Fin (n+3)) := fun h =>
      Fin.succ_ne_zero i (Fin.succ_injective _ (Fin.succ_injective _ h))
    rw [comp_apply, rotor, Equiv.Perm.mul_apply,
      Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) (Fin.succ_succ_ne_one _),
      Equiv.swap_apply_of_ne_of_ne (Fin.succ_succ_ne_one _) h₄]
    rfl

/-- Keep the first position and permute the others. -/
def lift (π : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n+1)) := Equiv.Perm.decomposeFin.symm (0, π)

theorem lift_zero (π : Equiv.Perm (Fin n)) : lift π 0 = 0 :=
  Equiv.Perm.decomposeFin_symm_apply_zero 0 π

theorem lift_succ (π : Equiv.Perm (Fin n)) (i : Fin n) : lift π i.succ = (π i).succ := by
  rw [lift, Equiv.Perm.decomposeFin_symm_apply_succ, Equiv.swap_self, Equiv.refl_apply]

theorem cons_lift {α : Type*} (a : α) (l : Fin n → α) (π : Equiv.Perm (Fin n)) :
    (Fin.cons a l : Fin (n+1) → α) ∘ lift π = Fin.cons a (l ∘ π) := by
  funext i
  refine Fin.cases ?_ (fun i => ?_) i
  · rw [comp_apply, lift_zero, Fin.cons_zero, Fin.cons_zero]
  · rw [comp_apply, lift_succ, Fin.cons_succ, Fin.cons_succ, comp_apply]

/-- A change at any position is a change of the first label after an exchange. -/
theorem front {α : Type*} (l : Fin (n+1) → α) (i : Fin (n+1)) (a : α) :
    update l i a ∘ Equiv.swap 0 i = Fin.cons a (Fin.tail (l ∘ Equiv.swap 0 i)) := by
  funext k
  refine Fin.cases ?_ (fun k => ?_) k
  · rw [comp_apply, Equiv.swap_apply_left, update_self, Fin.cons_zero]
  · have h : Equiv.swap 0 i k.succ ≠ i := fun h => Fin.succ_ne_zero k
      ((Equiv.swap (0 : Fin (n+1)) i).injective (h.trans (Equiv.swap_apply_left 0 i).symm))
    rw [comp_apply, update_of_ne h, Fin.cons_succ]
    rfl

/-- Exchange the first two insertions. -/
theorem swap_head (hs : IsSplit Δ Bj Bt P Q G) (a b : Label) (l : Fin n → Label)
    {p q : Point 2} {x : Config 2 n} (hx : Injective (Fin.cons p (Fin.cons q x) : Config 2 (n+2))) :
    G (n+2) (Fin.cons b (Fin.cons a l)) (Fin.cons q (Fin.cons p x)) =
      G (n+2) (Fin.cons a (Fin.cons b l)) (Fin.cons p (Fin.cons q x)) := by
  have h := hs.permutation (n+2) (Fin.cons a (Fin.cons b l)) _ hx (Equiv.swap 0 1)
  rwa [cons_swap, cons_swap] at h

/-- Bring the third insertion to the front. -/
theorem rotate_head (hs : IsSplit Δ Bj Bt P Q G) (a b c : Label) (l : Fin n → Label)
    {p q r : Point 2} {x : Config 2 n}
    (hx : Injective (Fin.cons p (Fin.cons q (Fin.cons r x)) : Config 2 (n+3))) :
    G (n+3) (Fin.cons c (Fin.cons a (Fin.cons b l))) (Fin.cons r (Fin.cons p (Fin.cons q x))) =
      G (n+3) (Fin.cons a (Fin.cons b (Fin.cons c l)))
        (Fin.cons p (Fin.cons q (Fin.cons r x))) := by
  have h := hs.permutation (n+3) (Fin.cons a (Fin.cons b (Fin.cons c l))) _ hx (rotor n)
  rwa [cons_rotor, cons_rotor] at h

/-- The insertion s is a fixed linear combination of the insertions t. -/
def Expands {κ : Type} [Fintype κ] (G : Mixed) (s : Label) (w : κ → ℝ) (t : κ → Label) : Prop :=
  ∀ n (l : Fin n → Label) (x : Config 2 (n+1)), Injective x →
    G (n+1) (Fin.cons s l) x = ∑ k, w k * G (n+1) (Fin.cons (t k) l) x

theorem linear_sum {κ : Type} [Fintype κ] [DecidableEq κ] {f : (κ → ℝ) → ℝ}
    (hf : IsLinearMap ℝ f) (v : κ → ℝ) : f v = ∑ k, v k * f (Pi.single k 1) := by
  let L : (κ → ℝ) →ₗ[ℝ] ℝ := hf.mk' f
  have hv : v = ∑ k, v k • (Pi.single k 1 : κ → ℝ) := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  change L v = ∑ k, v k * L (Pi.single k 1)
  conv_lhs => rw [hv]
  rw [map_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [map_smul, smul_eq_mul]

theorem spin_expands (hs : IsSplit Δ Bj Bt P Q G) (v : Current.SpinVector) :
    Expands G (.inl (.inl v)) v spin := by
  intro n l x hx
  have h := hs.spinLinear (n+1) (Fin.cons (spin 0) l) x hx 0
  simp only [Fin.update_cons_zero] at h
  exact linear_sum h v

theorem axial_expands (hs : IsSplit Δ Bj Bt P Q G) (v : Point 2) :
    Expands G (axial v) v (fun k => axial (axis k)) := by
  intro n l x hx
  have h := hs.currentLinear (n+1) (Fin.cons (spin 0) l) x hx 0
  simp only [Fin.update_cons_zero] at h
  exact linear_sum h v

open scoped Classical in
private def mark (good : Label → Prop) (s : Label) : ℕ := if good s then 0 else 1

private def count (good : Label → Prop) (l : Fin n → Label) : ℕ := ∑ i, mark good (l i)

private theorem count_cons (good : Label → Prop) (s : Label) (l : Fin n → Label) :
    count good (Fin.cons s l) = mark good s + count good l := by
  simp only [count, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]

private theorem mark_good {good : Label → Prop} {s : Label} (h : good s) : mark good s = 0 :=
  ite_eq_left h

private theorem mark_bad {good : Label → Prop} {s : Label} (h : ¬ good s) : mark good s = 1 :=
  ite_eq_right h

/-- Replace the labels outside the class one at a time. A step can use
one or two labels of the class instead of the first label. -/
theorem word_induction (good : Label → Prop) (Φ : ∀ n : ℕ, (Fin n → Label) → Prop)
    (base : ∀ n l, (∀ i, good (l i)) → Φ n l)
    (perm : ∀ n l (π : Equiv.Perm (Fin n)), Φ n (l ∘ π) → Φ n l)
    (step : ∀ n (l : Fin n → Label) s, ¬ good s →
      (∀ a, good a → Φ (n+1) (Fin.cons a l)) →
      (∀ a b, good a → good b → Φ (n+2) (Fin.cons a (Fin.cons b l))) →
        Φ (n+1) (Fin.cons s l)) : ∀ n l, Φ n l := by
  intro n l
  induction d : count good l using Nat.strong_induction_on generalizing n with
  | ind d ih =>
    by_cases ht : ∀ i, good (l i)
    · exact base n l ht
    · obtain ⟨i, hi⟩ := not_forall.mp ht
      cases n with
      | zero => exact Fin.elim0 i
      | succ n =>
        let π := Equiv.swap 0 i
        let r := Fin.tail (l ∘ π)
        have he : l ∘ π = Fin.cons (l i) r := by
          have h0 : (l ∘ π) 0 = l i := by simp [π]
          rw [← h0]
          exact (Fin.cons_self_tail _).symm
        have hc : count good (l ∘ π) = count good l :=
          Equiv.sum_comp π fun i => mark good (l i)
        rw [he, count_cons, mark_bad hi, d] at hc
        apply perm _ l π
        rw [he]
        refine step n r _ hi (fun a ha => ?_) fun a b ha hb => ?_
        · exact ih _ (by rw [count_cons, mark_good ha]; omega) _ _ rfl
        · exact ih _ (by rw [count_cons, mark_good ha, count_cons, mark_good hb]; omega) _ _ rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint.Conserved
end
