module

public import ONModel3D.StatisticalMechanics.Stiffness.Spectator.Walk
public import Mathlib.Basic.ENNReal.Inv
public import Mathlib.Logic.Equiv.Fin.Rotate

/-! Closed walks without a base point, weighted by the inverse of their length.
Marking a departure from one site gives the closed walks based at this site.
Reversal keeps the counts and changes the sign of every flow -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Spectator


open scoped ENNReal

variable {V D : Type*}

/-- A nonempty cyclic sequence of oriented edges. -/
abbrev Loop (D : Type*) : Type _ := Σ n : ℕ, Fin (n + 1) → D

/-- The counts of the departures of a loop. -/
def loopVisits [DecidableEq V] (s : D → V) (l : Loop D) : V → ℕ := visits s l.2

open scoped Classical in
/-- The weight of a loop, one share for each base point. -/
def loopWeight (s t : D → V) (f : D → ℝ≥0∞) (l : Loop D) : ℝ≥0∞ :=
  if IsClosed s t l.2 then (∏ i, f (l.2 i)) * ((l.1 + 1 : ℕ) : ℝ≥0∞)⁻¹ else 0

/-- The sum of a real edge function along a loop. -/
def loopSum (a : D → ℝ) (l : Loop D) : ℝ := ∑ i, a (l.2 i)

variable {s t : D → V} {f : D → ℝ≥0∞} {x : V}

/-- Change the base point. -/
def turnIndex {n : ℕ} (k : Fin (n + 1)) : (Fin (n + 1) → D) ≃ (Fin (n + 1) → D) :=
  (Equiv.addRight k).arrowCongr (Equiv.refl D)

theorem turnIndex_apply {n : ℕ} (k : Fin (n + 1)) (d : Fin (n + 1) → D) (i : Fin (n + 1)) :
    turnIndex k d i = d (i - k) := by
  simp [turnIndex, Equiv.arrowCongr, sub_eq_add_neg]

theorem isClosed_turn {n : ℕ} (k : Fin (n + 1)) (d : Fin (n + 1) → D) :
    IsClosed s t (turnIndex k d) ↔ IsClosed s t d := by
  simp only [IsClosed, turnIndex_apply]
  constructor
  · intro h i
    have h1 := h (i + k)
    rwa [add_sub_cancel_right, add_right_comm, add_sub_cancel_right] at h1
  · intro h i
    rw [h, sub_add_eq_add_sub]

theorem sum_turn {n : ℕ} {M : Type*} [AddCommMonoid M] (k : Fin (n + 1))
    (d : Fin (n + 1) → D) (g : D → M) : ∑ i, g (turnIndex k d i) = ∑ i, g (d i) :=
  (Fintype.sum_congr _ _ fun i => by rw [turnIndex_apply]; rfl).trans
    ((Equiv.subRight k).sum_comp fun i => g (d i))

theorem prod_turn {n : ℕ} {M : Type*} [CommMonoid M] (k : Fin (n + 1))
    (d : Fin (n + 1) → D) (g : D → M) : ∏ i, g (turnIndex k d i) = ∏ i, g (d i) :=
  (Fintype.prod_congr _ _ fun i => by rw [turnIndex_apply]; rfl).trans
    ((Equiv.subRight k).prod_comp fun i => g (d i))

variable [DecidableEq V] [Fintype D]

open scoped Classical in
theorem marked_length (n : ℕ) (F : (V → ℕ) → ℝ≥0∞) (m : V → ℕ) :
    (∑ d : Fin (n + 1) → D, loopWeight s t f ⟨n, d⟩ * (visits s d x : ℝ≥0∞) *
      F (m + visits s d)) = walk s t f x (n + 1) x F m := by
  let P (d : Fin (n + 1) → D) : ℝ≥0∞ :=
    if IsClosed s t d then (∏ i, f (d i)) * F (m + visits s d) else 0
  have hP (k : Fin (n + 1)) (d : Fin (n + 1) → D) : P (turnIndex k d) = P d := by
    have hv : visits s (turnIndex k d) = visits s d := sum_turn k d fun e => unit (s e)
    simp only [P, isClosed_turn, prod_turn k d f, hv]
  have hc (d : Fin (n + 1) → D) : (visits s d x : ℝ≥0∞) =
      ∑ i, if s (d i) = x then (1 : ℝ≥0∞) else 0 := by
    rw [visits, Finset.sum_apply, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : s (d i) = x
    · simp [unit, h]
    · simp [unit, h, Ne.symm h]
  have h0 (d : Fin (n + 1) → D) : loopWeight s t f ⟨n, d⟩ * (visits s d x : ℝ≥0∞) *
      F (m + visits s d) = ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ *
        ∑ i, P d * if s (d i) = x then (1 : ℝ≥0∞) else 0 := by
    rw [← Finset.mul_sum, ← hc]
    simp only [loopWeight, P]
    split_ifs <;> ring
  have h1 (i : Fin (n + 1)) : (∑ d : Fin (n + 1) → D, P d * if s (d i) = x then (1 : ℝ≥0∞) else 0) =
      ∑ d : Fin (n + 1) → D, P d * if s (d 0) = x then (1 : ℝ≥0∞) else 0 := by
    rw [← (turnIndex i).sum_comp]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [hP, turnIndex_apply, sub_self]
  rw [Finset.sum_congr rfl fun d _ => h0 d, ← Finset.mul_sum, Finset.sum_comm,
    Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← mul_assoc, ENNReal.inv_mul_cancel
      (Nat.cast_ne_zero.mpr n.succ_ne_zero) (ENNReal.natCast_ne_top _), one_mul, walk_eq_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  by_cases h : s (d 0) = x
  · subst h
    simp only [P, isClosed_iff, ite_true, mul_one]
  · have h2 : ¬ IsPath s t x (n + 1) x d := fun h2 => h h2.1
    simp only [h, h2, ite_false, mul_zero]

/-- A loop marked at one departure from `x` is a closed walk based at `x`. -/
theorem step_loop_marked (F : (V → ℕ) → ℝ≥0∞) (m : V → ℕ) :
    step (loopVisits s) (fun l => loopWeight s t f l * (loopVisits s l x : ℝ≥0∞)) F m =
      ∑' n, walk s t f x (n + 1) x F m := by
  rw [step, tsum_sigma']
  refine tsum_congr fun n => ?_
  rw [tsum_fintype]
  exact marked_length n F m

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Spectator
end
