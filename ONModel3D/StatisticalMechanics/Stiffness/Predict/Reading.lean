module

public import ONModel3D.StatisticalMechanics.Stiffness.Predict.Part
public import ONModel3D.StatisticalMechanics.Stiffness.Predict.Leaf
import Mathlib.Tactic

/-! Sign vectors at a set of slots and fixed vectors elsewhere, with the two real
functionals of continuity/real-wick.md, lines 38–49. Different slots are
independent, so the mean square of a rank-one edge weight factors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Predict

open Finset Function FixedCenter.Large.Wick
open scoped ComplexConjugate

variable {τ κ : Type*} [DecidableEq τ]

/-- Sign vectors at the slots in `S` and the vectors `u` elsewhere. -/
def reading (S : Finset τ) (u : τ → κ → ℝ) (σ : τ → κ → ℤˣ) (a : τ) : κ → ℝ :=
  if a ∈ S then sign (σ a) else u a

theorem abs_reading_le {S : Finset τ} {u : τ → κ → ℝ} (hu : ∀ a k, |u a k| ≤ 1) (σ : τ → κ → ℤˣ)
    (a : τ) (k : κ) : |reading S u σ a k| ≤ 1 := by
  rw [reading]
  split_ifs
  · exact (abs_sign _ _).le
  · exact hu a k

theorem lifted_reading (S : Finset τ) (u : τ → κ → ℝ) (σ : τ → κ → ℤˣ) :
    lifted (reading S u σ) = fill S σ (lifted u) := by
  funext a k
  simp only [lifted, reading, fill]
  split_ifs <;> rfl

variable [Fintype τ] [Fintype κ] [DecidableEq κ]

theorem avg_eval {X : Type*} [Fintype X] [Nonempty X] (a : τ) (g : X → ℝ) :
    avg (fun σ : τ → X => g (σ a)) = avg g := by
  rw [← avg_update a]
  simp only [update_self, avg_const]

/-- Functions of two different slots are independent. -/
theorem avg_eval_mul {X : Type*} [Fintype X] [Nonempty X] {a b : τ} (hab : a ≠ b) (g g' : X → ℝ) :
    avg (fun σ : τ → X => g (σ a) * g' (σ b)) = avg g * avg g' := by
  rw [← avg_update a]
  simp only [update_self, update_of_ne hab.symm, avg_const_mul, avg_eval]
  rw [mul_comm, ← avg_const_mul]
  simp only [mul_comm]

/-- The mean square of a linear reading of signs. -/
theorem avg_dot_sq (f : κ → ℝ) : avg (fun s : κ → ℤˣ => dot f (sign s) ^ 2) = ∑ k, f k ^ 2 := by
  have h (s : κ → ℤˣ) : dot f (sign s) ^ 2 = ∑ k, ∑ l, f k * f l * (sign s k * sign s l) := by
    rw [dot, sq, sum_mul_sum]
    exact sum_congr rfl fun k _ => sum_congr rfl fun l _ => by ring
  simp only [h, avg_sum, avg_const_mul, avg_sign, mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ,
    ite_true, sq]

theorem reading_square_le {S : Finset τ} {u : τ → κ → ℝ} (hu : ∀ a, ∑ k, u a k ^ 2 ≤ 1) {a b : τ}
    (hab : a ≠ b) {f : κ → ℝ} (hf : ∑ k, f k ^ 2 ≤ 1) :
    avg (fun σ => dot f (reading S u σ a) ^ 2 * dot f (reading S u σ b) ^ 2) ≤ 1 := by
  let g (a : τ) (s : κ → ℤˣ) : ℝ := if a ∈ S then dot f (sign s) ^ 2 else dot f (u a) ^ 2
  have hg (a : τ) (σ : τ → κ → ℤˣ) : dot f (reading S u σ a) ^ 2 = g a (σ a) := by
    simp only [reading, g]
    split_ifs <;> rfl
  have hg0 (a : τ) (s : κ → ℤˣ) : 0 ≤ g a s := by
    simp only [g]
    split_ifs <;> positivity
  have hg1 (a : τ) : avg (g a) ≤ 1 := by
    simp only [g]
    split_ifs
    · rwa [avg_dot_sq]
    · rw [avg_const]
      refine (sum_mul_sq_le_sq_mul_sq univ f (u a)).trans ?_
      exact (mul_le_mul hf (hu a) (sum_nonneg fun k _ => sq_nonneg _) zero_le_one).trans_eq (one_mul 1)
  simp only [hg]
  rw [avg_eval_mul hab]
  exact (mul_le_mul (hg1 a) (hg1 b) (avg_nonneg (hg0 b)) zero_le_one).trans_eq (one_mul 1)

/-- The deviation of the mean of the slot `i` from `c`. -/
def residue (S : Finset τ) (i : τ) (c : ℝ) :
    ((τ → κ → ℤˣ) → Finset (τ ⊕ τ) → ℂ) →ₗ[ℝ] ℝ where
  toFun p := avg fun σ => (p σ (S.disjSum (insert i S))).re - c * (p σ (S.disjSum S)).re
  map_add' p q := by
    rw [← avg_add]
    refine congrArg avg (funext fun σ => ?_)
    simp only [Pi.add_apply, Complex.add_re]
    ring
  map_smul' t p := by
    rw [smul_eq_mul, ← avg_const_mul]
    refine congrArg avg (funext fun σ => ?_)
    simp only [Pi.smul_apply, Complex.smul_re, smul_eq_mul, RingHom.id_apply]
    ring

/-- The excess of the second moments over the product of the means and a trail sum. -/
def surplus (q : τ → τ → ℝ) (S : Finset τ) (i j : τ) (c : ℝ) :
    ((τ → κ → ℤˣ) → Finset (τ ⊕ τ) → ℂ) →ₗ[ℝ] ℝ where
  toFun p := avg (fun σ => (p σ ((insert i S).disjSum (insert j S)) +
      p σ (S.disjSum (insert i (insert j S)))).re - 2 * c * (p σ (S.disjSum (insert j S))).re) -
    trail q j (fun T => avg fun σ => (p σ (T.disjSum T)).re) S i
  map_add' p r := by
    have h (T : Finset τ) : avg (fun σ => ((p + r) σ (T.disjSum T)).re) =
        avg (fun σ => (p σ (T.disjSum T)).re) + avg fun σ => (r σ (T.disjSum T)).re := by
      rw [← avg_add]
      rfl
    simp only [h, trail_add]
    rw [← add_sub_add_comm, ← avg_add]
    refine congrArg (· - _) (congrArg avg (funext fun σ => ?_))
    simp only [Pi.add_apply, Complex.add_re]
    ring
  map_smul' t p := by
    have h (T : Finset τ) : avg (fun σ => ((t • p) σ (T.disjSum T)).re) =
        t * avg fun σ => (p σ (T.disjSum T)).re := by
      rw [← avg_const_mul]
      refine congrArg avg (funext fun σ => ?_)
      simp only [Pi.smul_apply, Complex.smul_re, smul_eq_mul]
    have h1 := trail_smul q j t (fun T => avg fun σ => (p σ (T.disjSum T)).re) S i
    simp only [smul_eq_mul] at h1
    simp only [h, h1, RingHom.id_apply, smul_eq_mul]
    rw [mul_sub, ← avg_const_mul]
    refine congrArg (· - _) (congrArg avg (funext fun σ => ?_))
    simp only [Pi.smul_apply, Complex.add_re, Complex.smul_re, smul_eq_mul]
    ring

variable {q : τ → τ → ℝ} {S : Finset τ} {i j : τ} {p : (τ → κ → ℤˣ) → Finset (τ ⊕ τ) → ℂ}

theorem abs_residue_le (c : ℝ) {B : ℝ} (hp : ∀ σ T, ‖p σ T‖ ≤ B) :
    |residue S i c p| ≤ (1 + |c|) * B := by
  have h (σ T) : |(p σ T).re| ≤ B := (Complex.abs_re_le_norm _).trans (hp σ T)
  refine (abs_avg_le _).trans ((avg_mono fun σ => ?_).trans_eq (avg_const _))
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, add_mul, one_mul]
  exact add_le_add (h _ _) (mul_le_mul_of_nonneg_left (h _ _) (abs_nonneg _))

theorem abs_surplus_le (hq : ∀ s t, 0 ≤ q s t) (c : ℝ) {B : ℝ} (hp : ∀ σ T, ‖p σ T‖ ≤ B) :
    |surplus q S i j c p| ≤ (2 + 2 * |c| + trail q j (fun _ => (1:ℝ)) S i) * B := by
  have h (σ T) : |(p σ T).re| ≤ B := (Complex.abs_re_le_norm _).trans (hp σ T)
  have ht := abs_trail_le hq j (φ := fun T => avg fun σ => (p σ (T.disjSum T)).re)
    (fun T => (abs_avg_le _).trans ((avg_mono fun σ => h σ _).trans_eq (avg_const B))) S i
  refine (abs_sub _ _).trans ((add_le_add ((abs_avg_le _).trans ((avg_mono fun σ => ?_).trans_eq
    (avg_const ((2 + 2 * |c|) * B)))) ht).trans_eq (by ring))
  rw [Complex.add_re]
  refine (abs_sub _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  rw [abs_mul, abs_mul, abs_two]
  have := mul_le_mul_of_nonneg_left (h σ (S.disjSum (insert j S))) (by positivity : 0 ≤ 2 * |c|)
  linarith [h σ ((insert i S).disjSum (insert j S)), h σ (S.disjSum (insert i (insert j S)))]

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Predict
end
