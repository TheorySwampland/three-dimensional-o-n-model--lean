module

public import ONModel3D.StatisticalMechanics.Stiffness.Spectator.Soup
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.Tuple.Basic

/-! Walks on a finite graph with weighted oriented edges, and the closed walks
with a base point. Each site is counted at every departure -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Spectator


open scoped ENNReal

variable {V D : Type*} [DecidableEq V] [Fintype D]

/-- The unit count at one site. -/
def unit (x : V) : V → ℕ := Pi.single x 1

/-- The sum over the walks of `n` steps from `y` to `x`, which shift the counts of
the departures. -/
def walk (s t : D → V) (f : D → ℝ≥0∞) (x : V) : ℕ → V → ((V → ℕ) → ℝ≥0∞) → (V → ℕ) → ℝ≥0∞
  | 0, y, F, m => if y = x then F m else 0
  | n + 1, y, F, m => ∑ d, if s d = y then f d * walk s t f x n (t d) F (m + unit y) else 0

variable {s t : D → V} {f : D → ℝ≥0∞} {x : V}

theorem walk_shift (n : ℕ) (y : V) (F : (V → ℕ) → ℝ≥0∞) (k m : V → ℕ) :
    walk s t f x n y (fun m => F (m + k)) m = walk s t f x n y F (m + k) := by
  induction n generalizing y m with
  | zero => rfl
  | succ n ih => simp only [walk, ih, add_right_comm]

/-- The departures along a finite sequence of oriented edges. -/
def visits (s : D → V) {n : ℕ} (d : Fin n → D) : V → ℕ := ∑ i, unit (s (d i))

/-- Consecutive edges fit, and the sequence leads from `y` to `x`. -/
def IsPath (s t : D → V) (x : V) : ∀ n : ℕ, V → (Fin n → D) → Prop
  | 0, y, _ => y = x
  | n + 1, y, d => s (d 0) = y ∧ IsPath s t x n (t (d 0)) fun i => d i.succ

open scoped Classical in
theorem walk_eq_sum (n : ℕ) (y : V) (F : (V → ℕ) → ℝ≥0∞) (m : V → ℕ) :
    walk s t f x n y F m = ∑ d : Fin n → D,
      if IsPath s t x n y d then (∏ i, f (d i)) * F (m + visits s d) else 0 := by
  induction n generalizing y m with
  | zero => simp [walk, IsPath, visits]
  | succ n ih =>
    rw [← (Fin.consEquiv fun _ : Fin (n + 1) => D).sum_comp, Fintype.sum_prod_type, walk]
    refine Finset.sum_congr rfl fun d _ => ?_
    simp only [ih, Finset.mul_sum]
    by_cases hd : s d = y
    · subst hd
      rw [ite_eq_left rfl]
      refine Finset.sum_congr rfl fun e _ => ?_
      have hv : visits s (Fin.cons d e : Fin (n + 1) → D) = unit (s d) + visits s e := by
        simp [visits, Fin.sum_univ_succ]
      simp only [Fin.consEquiv, Equiv.coe_fn_mk, IsPath, Fin.cons_zero, Fin.cons_succ, true_and,
        Fin.prod_univ_succ, hv, add_assoc, mul_ite, mul_zero, mul_assoc]
    · rw [ite_eq_right hd]
      refine (Finset.sum_eq_zero fun e _ => ite_eq_right fun h => hd ?_).symm
      exact h.1

omit [DecidableEq V] [Fintype D] in
theorem isPath_iff (n : ℕ) (y : V) (d : Fin (n + 1) → D) :
    IsPath s t x (n + 1) y d ↔ s (d 0) = y ∧
      (∀ i : Fin n, t (d i.castSucc) = s (d i.succ)) ∧ t (d (Fin.last n)) = x := by
  induction n generalizing y with
  | zero => simp [IsPath]
  | succ n ih =>
    rw [IsPath, ih, Fin.forall_fin_succ (n := n)]
    simp only [Fin.succ_last, Fin.castSucc_zero, Fin.succ_castSucc]
    constructor
    · rintro ⟨h0,h1,h2,h3⟩
      exact ⟨h0,⟨h1.symm,h2⟩,h3⟩
    · rintro ⟨h0,⟨h1,h2⟩,h3⟩
      exact ⟨h0,h1.symm,h2,h3⟩

/-- The last edge leads back to the first one. -/
def IsClosed (s t : D → V) {n : ℕ} (d : Fin (n + 1) → D) : Prop :=
  ∀ i, t (d i) = s (d (i + 1))

omit [DecidableEq V] [Fintype D] in
theorem isClosed_iff {n : ℕ} (d : Fin (n + 1) → D) :
    IsClosed s t d ↔ IsPath s t (s (d 0)) (n + 1) (s (d 0)) d := by
  rw [isPath_iff, IsClosed, Fin.forall_fin_succ']
  simp

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Spectator
end
