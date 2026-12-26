module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Strand.Number

/-! Swap the two sets of edge copies, reversing both sets when the
incidences at the central vertex have the same sign. Every conserved
flow is fixed by the resulting transformation of signed edge tables. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Strand

open PhaseDiagram Finset
open Five.Angular (Flow atom Z)
open Arrow (total net law avg mean slope scale cov part joint)
open Merge (charge flux half Orientation)

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] {u v : E → V}
  {J t : E → ℝ} {k c : E} {n : E → ℕ}

open scoped Classical
open XY.Current.Label (sign)

def swap (k c : E) (n : E → ℕ) : E → ℕ := n ∘ Equiv.swap k c

def turn (k c : E) (b : Bool) (m : E → ℤ) (e : E) : ℤ :=
  if b ∧ (e = k ∨ e = c) then -m (Equiv.swap k c e) else m (Equiv.swap k c e)

omit [Fintype E] in
theorem swap_k (k c : E) (n : E → ℕ) : swap k c n k = n c :=
  congrArg n (Equiv.swap_apply_left _ _)

omit [Fintype E] in
theorem swap_c (k c : E) (n : E → ℕ) : swap k c n c = n k :=
  congrArg n (Equiv.swap_apply_right _ _)

omit [Fintype E] in
theorem swap_twice (k c : E) (n : E → ℕ) : swap k c (swap k c n) = n :=
  funext fun e => congrArg n (Equiv.swap_apply_self k c e)

def swapPerm (k c : E) : Equiv.Perm (E → ℕ) :=
  ⟨swap k c, swap k c, swap_twice k c, swap_twice k c⟩

omit [Fintype E] in
theorem turn_twice (k c : E) (b : Bool) (m : E → ℤ) :
    turn k c b (turn k c b m) = m := by
  ext e
  by_cases he : e = k
  · subst e; cases b <;> simp [turn]
  by_cases hc : e = c
  · subst e; cases b <;> simp [turn]
  simp [turn, Equiv.swap_apply_of_ne_of_ne he hc, he, hc]

omit [Fintype V] [DecidableEq V] in
theorem Link.fixed (h : Link u v k c) (hoff : ∀ e, u e ≠ v e) :
    ∃ b : Bool, ∀ m, charge u v m = 1 → turn k c b m = m := by
  have aux (b : Bool) (m : E → ℤ) (e : E) (hk : e ≠ k) (hc : e ≠ c) :
      turn k c b m e = m e := by simp [turn, hk, hc, Equiv.swap_apply_of_ne_of_ne hk hc]
  rcases h.same_or_neg hoff with hs | hs
  · refine ⟨false, fun m hm => funext fun e => ?_⟩
    by_cases hk : e = k
    · subst e; simp [turn, hs m hm]
    by_cases hc : e = c
    · subst e; simp [turn, hs m hm]
    exact aux _ _ _ hk hc
  · refine ⟨true, fun m hm => funext fun e => ?_⟩
    by_cases hk : e = k
    · subst e; simp [turn, hs m hm]
    by_cases hc : e = c
    · subst e; simp [turn, hs m hm]
    exact aux _ _ _ hk hc

def orientSwap (k c : E) (b : Bool) (n : E → ℕ) :
    Orientation n ≃ Orientation (swap k c n) :=
  (Equiv.piCongrLeft (fun e => Fin (n e) → Bool) (Equiv.swap k c)).symm.trans
    (Equiv.piCongrRight fun e =>
      Equiv.arrowCongr (Equiv.refl _) (if b ∧ (e = k ∨ e = c) then Equiv.boolNot else Equiv.refl _))

omit [Fintype E] in
theorem flux_swap (k c : E) (b : Bool) (x : Orientation n) :
    flux (orientSwap k c b n x) = turn k c b (flux x) := by
  funext e
  change (∑ j, sign ((if b ∧ (e = k ∨ e = c) then Equiv.boolNot else Equiv.refl _)
    (x (Equiv.swap k c e) j))) = _
  unfold turn
  split
  · rw [flux, ← sum_neg_distrib]
    exact sum_congr rfl fun j _ => by cases x (Equiv.swap k c e) j <;> rfl
  · rfl

omit [Fintype V] [DecidableEq V] in
theorem Link.current_swap (h : Link u v k c) (hoff : ∀ e, u e ≠ v e)
    (t : E → ℝ) (n : E → ℕ) (e : E) :
    current u v t (swap k c n) e = current u v t n e := by
  obtain ⟨b,hb⟩ := h.fixed hoff
  symm
  refine Fintype.sum_equiv (orientSwap k c b n) _ _ fun x => ?_
  rw [half, half, flux_swap]
  by_cases hx : charge u v (flux x) = 1
  · rw [hb _ hx]
  have hy : charge u v (turn k c b (flux x)) ≠ 1 := by
    intro he
    have ht := hb _ he
    rw [turn_twice] at ht
    exact hx (ht.symm ▸ he)
  simp [Merge.tilt, hx, hy]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Strand
end
