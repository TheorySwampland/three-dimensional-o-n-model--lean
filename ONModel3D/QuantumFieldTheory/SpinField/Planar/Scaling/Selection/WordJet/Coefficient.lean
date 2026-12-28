module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Table
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! From individual coefficient moments to a moment of the common
exceptional-set cutoff. All exponents are fixed before taking a limit.
No independence between records or between legs is used. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet

open Finset PowerSeries

variable {Ω I : Type*} {s : Finset Ω} {q : Ω → ℝ} {u : Finset I} {K : ℝ} {d : ℕ}

theorem sum_moment (hq : ∀ x ∈ s, 0 ≤ q x) (hu : u.Nonempty) (X : Ω → I → ℝ)
    (hx : ∀ x ∈ s, ∀ i ∈ u, 0 ≤ X x i)
    (hm : ∀ i ∈ u, ∑ x ∈ s, q x * X x i ^ d ≤ K) :
    ∑ x ∈ s, q x * (∑ i ∈ u, X x i)^d ≤ (u.card : ℝ)^(d+1) * K := by
  calc
    _ ≤ ∑ x ∈ s, (u.card : ℝ)^d * (∑ i ∈ u, q x * X x i ^ d) := by
      refine sum_le_sum fun x hs => ?_
      obtain ⟨i, hi, hi'⟩ := exists_max_image u (X x) hu
      have h₁ : ∑ j ∈ u, X x j ≤ (u.card : ℝ) * X x i := by
        simpa only [sum_const, nsmul_eq_mul] using sum_le_sum hi'
      rw [← mul_sum, mul_left_comm]
      refine mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (sum_nonneg (hx x hs)) h₁ _).trans ?_)
        (hq x hs)
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left
        (single_le_sum (f := fun j => X x j ^ d) (fun j hj => pow_nonneg (hx x hs j hj) _) hi)
        (by positivity)
    _ ≤ _ := by
      rw [← mul_sum, sum_comm, pow_succ, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      simpa only [sum_const, nsmul_eq_mul] using sum_le_sum hm

namespace Table

variable (t : Table) {r : ℝ} {m : ℕ}

/-- At a leg these are the marginal, reference root and forecast. The
additional slot is the joint density with the unit and zero as padding. -/
def channel (x : t.Ω) : Option t.I → Fin 3 → PowerSeries ℝ
  | none, 0 => 1
  | none, 1 => t.density x
  | none, 2 => 0
  | some i, 0 => (t.leg x i).d
  | some i, 1 => (t.leg x i).u
  | some i, 2 => (t.leg x i).f

/-- A moment test involving just one coefficient at a time. -/
def Individual (r : ℝ) (j d : ℕ) (K : ℝ) : Prop :=
  ∀ i ∈ t.legs.insertNone, ∀ k : Fin 3,
    ∑ x ∈ t.atoms, t.q x * (|coeff j (t.channel x i k)| * |r^2|^j)^d ≤ K

def weight (m : ℕ) (r : ℝ) (x : t.Ω) (i : Option t.I) : ℝ :=
  ∑ k : Fin 3, radius realNorm m (r^2) (t.channel x i k)

theorem size_le (m : ℕ) (r : ℝ) (x : t.Ω) :
    t.size m r x ≤ 16 * ∑ i ∈ t.legs.insertNone, t.weight m r x i := by
  rw [sum_insertNone, mul_add, size]
  refine add_le_add ?_ ?_
  · simp only [weight, Fin.sum_univ_three, channel, radius_one, realNorm_eq, abs_one, map_zero, add_zero]
    linarith only [apply_nonneg (radius realNorm m (r^2)) (t.density x)]
  · rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    simp [weight, Fin.sum_univ_three, channel, Leg.size]

theorem weight_moment (h : ∀ j ∈ range (m+1), t.Individual r j d K)
    (i : Option t.I) (hi : i ∈ t.legs.insertNone) :
    ∑ x ∈ t.atoms, t.q x * (t.weight m r x i)^d ≤
      (3:ℝ)^(d+1) * ((m+1:ℝ)^(d+1) * K) := by
  have hc : (univ : Finset (Fin 3)).Nonempty := univ_nonempty
  have hn : ((univ : Finset (Fin 3)).card : ℝ) = 3 := by simp
  rw [← hn]
  refine sum_moment t.q_nonneg hc
    (fun x k => radius realNorm m (r^2) (t.channel x i k))
    (fun _ _ _ _ => apply_nonneg _ _) (fun k _ => ?_)
  have hr : (range (m+1)).Nonempty := nonempty_range_iff.mpr (Nat.succ_ne_zero _)
  have hm : ((range (m+1)).card : ℝ) = m+1 := by simp
  rw [← hm]
  simp only [radius_eq, realNorm_eq]
  exact sum_moment t.q_nonneg hr (fun x j => |coeff j (t.channel x i k)| * |r^2|^j)
    (fun _ _ _ _ => by positivity) (fun j hj => h j hj i hi k)

/-- A fixed polynomial in the length is the only loss in a fixed moment.
In particular the order m does not occur in an exponential in the length. -/
theorem moment_le (h : ∀ j ∈ range (m+1), t.Individual r j d K) :
    t.moment m r d ≤ ((t.legs.card+1:ℝ) * (48 * (m+1:ℝ)))^(d+1) * K := by
  have h₁ := sum_moment t.q_nonneg (insertNone_nonempty (s := t.legs))
    (t.weight m r) (fun _ _ _ _ => sum_nonneg fun _ _ => apply_nonneg _ _) (t.weight_moment h)
  unfold moment
  calc
    _ ≤ ∑ x ∈ t.atoms, (16:ℝ)^d *
        (t.q x * (∑ i ∈ t.legs.insertNone, t.weight m r x i)^d) := by
      refine sum_le_sum fun x hx => ?_
      rw [mul_left_comm, ← mul_pow]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (zero_le_one.trans (t.one_le_size _ _ _)) (t.size_le _ _ _) _) (t.q_nonneg x hx)
    _ ≤ _ := by
      rw [← mul_sum]
      refine (mul_le_mul (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 16) (Nat.le_succ d))
        h₁ (sum_nonneg fun x hx => mul_nonneg (t.q_nonneg x hx)
          (pow_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ => apply_nonneg _ _) _))
        (by positivity)).trans_eq ?_
      rw [card_insertNone, Nat.cast_add, Nat.cast_one, show (48:ℝ) = 16 * 3 by norm_num]
      simp only [mul_pow, Nat.succ_eq_add_one]
      ring

end Table
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet
