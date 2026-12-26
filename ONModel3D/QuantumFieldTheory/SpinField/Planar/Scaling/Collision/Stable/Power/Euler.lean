module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Stable.Definition
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Mark one occupied positive slot in a product of first-order factors.
Neutrality fixes the number of possible marks and grouping identical slots
gives an exact recursion in their multiplicities. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Stable.Power

variable {I J : Type} {F : Data I}

private theorem perm (hs : Symmetric F) (l : List (Factor I)) {p p' : List I}
    (hp : List.Perm p p') (n : List I) : gen F l p n = gen F l p' n := by
  induction l generalizing p p' n with
  | nil => exact hs.perm hp (List.Perm.refl n)
  | cons b l ih =>
    rcases b with ⟨a, _ | _, u⟩
    · simp only [gen, ih hp]
    · simp only [gen, ih hp, ih (hp.cons u)]

private def block (u : I) (c : ℂ) (m : ℕ) (l : List (Factor I)) : List (Factor I) :=
  List.replicate m (c, true, u) ++ l

private theorem gen_succ (u : I) (c : ℂ) (m : ℕ) (l : List (Factor I)) (p n : List I) :
    gen F (block u c (m+1) l) p n =
      gen F (block u c m l) p n + c * gen F (block u c m l) (u :: p) n := by
  simp only [block, List.replicate_succ, List.cons_append, gen]

private theorem mark (hs : Symmetric F) (s : Finset J) (x : J → I) (w : J → ℂ)
    (l : List (Factor I)) (t : J → List (Factor I)) (n : List I)
    (hl : ∀ p : List I, ((n.length : ℂ) - p.length) * gen F l p n =
      ∑ j ∈ s, w j * gen F (t j) (x j :: p) n)
    (u : I) (c : ℂ) (m : ℕ) (p : List I) :
    ((n.length : ℂ) - p.length) * gen F (block u c m l) p n =
      (m : ℂ) * c * gen F (block u c (m-1) l) (u :: p) n +
      ∑ j ∈ s, w j * gen F (block u c m (t j)) (x j :: p) n := by
  induction m generalizing p with
  | zero => simpa [block] using hl p
  | succ m ih =>
    have tail :
        ∑ j ∈ s, w j * gen F (block u c (m+1) (t j)) (x j :: p) n =
        (∑ j ∈ s, w j * gen F (block u c m (t j)) (x j :: p) n) +
        c * (∑ j ∈ s, w j * gen F (block u c m (t j)) (x j :: u :: p) n) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [gen_succ, perm hs _ (List.Perm.swap (x j) u p)]
      ring
    have head :
        (m : ℂ) * c * gen F (block u c (m-1) l) (u :: p) n +
        c * ((m : ℂ) * c * gen F (block u c (m-1) l) (u :: u :: p) n) =
        (m : ℂ) * c * gen F (block u c m l) (u :: p) n := by
      cases m with
      | zero => simp
      | succ m =>
        rw [Nat.add_sub_cancel, gen_succ]
        ring
    have hu := ih (u :: p)
    rw [List.length_cons, Nat.cast_add, Nat.cast_one] at hu
    rw [tail, gen_succ, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    linear_combination ih p + c * hu + head

/-- All first-order slots grouped by label. -/
def blocks (x : J → I) (a : J → ℂ) (M : J → ℕ) (l : List J) : List (Factor I) :=
  l.flatMap (fun j => List.replicate (M j) (a j, true, x j))

/-- The multiplicities left after marking a slot at label `j`. -/
def dropOne [DecidableEq J] (M : J → ℕ) (j i : J) : ℕ :=
  if i = j then M i - 1 else M i

theorem euler [DecidableEq J] (hs : Symmetric F) (x : J → I) (a : J → ℂ) (M : J → ℕ)
    (l : List J) (hl : l.Nodup) (p n : List I) :
    ((n.length : ℂ) - p.length) * gen F (blocks x a M l) p n =
      ∑ j ∈ l.toFinset, (M j : ℂ) * a j * gen F (blocks x a (dropOne M j) l) (x j :: p) n := by
  induction l generalizing p with
  | nil =>
    simp only [blocks, List.flatMap_nil, gen, List.toFinset_nil, Finset.sum_empty]
    by_cases h : p.length = n.length
    · rw [h, sub_self, zero_mul]
    · rw [hs.neutral p n h, mul_zero]
  | cons j l ih =>
    obtain ⟨hj, hn⟩ := List.nodup_cons.mp hl
    have ht : blocks x a (dropOne M j) l = blocks x a M l := by
      apply List.flatMap_congr
      intro i hi
      have hij : i ≠ j := fun h => hj (h ▸ hi)
      simp only [dropOne, ite_eq_right hij]
    have head : blocks x a (dropOne M j) (j :: l) =
        block (x j) (a j) (M j - 1) (blocks x a M l) := by
      change block (x j) (a j) (dropOne M j j) (blocks x a (dropOne M j) l) = _
      rw [ht]
      simp only [dropOne, ite_true]
    rw [List.toFinset_cons, Finset.sum_insert (by simpa using hj), head]
    refine (mark hs l.toFinset x (fun i => (M i : ℂ) * a i) (blocks x a M l)
      (fun i => blocks x a (dropOne M i) l) n (ih hn) (x j) (a j) (M j) p).trans ?_
    refine congrArg (_ + ·) (Finset.sum_congr rfl fun i hi => ?_)
    have hji : j ≠ i := fun h => hj (h.symm ▸ List.mem_toFinset.mp hi)
    change _ = _ * gen F (block (x j) (a j) (dropOne M i j) (blocks x a (dropOne M i) l)) _ _
    rw [show dropOne M i j = M j by simp only [dropOne, ite_eq_right hji]]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Stable.Power
end
