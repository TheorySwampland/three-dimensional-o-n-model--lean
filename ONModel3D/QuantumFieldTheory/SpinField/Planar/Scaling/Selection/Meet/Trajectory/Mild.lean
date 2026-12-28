module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Green.Rate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Resolvent.Sequence
import Mathlib.Tactic.Positivity

/-! Uniform subexponential coefficients and their readings at fixed
and moving positions. No upper bound on the outer window is needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Trajectory

open Asymptotics Green Resolvent Real Filter Finset
open scoped Topology

variable {ι E I : Type*} [NormedAddCommGroup E] {l : Filter ι} {f g : ι → ℤ → E}
    {x y : ι → ℤ → ℝ}

/-- Exponential growth of arbitrarily small rate, with a common
constant for *every* layer, however long the outer window. -/
def Mild (l : Filter ι) (f : ι → ℤ → E) : Prop :=
  ∀ γ > (0:ℝ), ∃ C ≥ (0:ℝ), ∀ᶠ s in l, ∀ i, ‖f s i‖ ≤ C * discount γ i

theorem Mild.const (l : Filter ι) (x : E) : Mild l (fun _ _ => x) :=
  fun _ hγ => ⟨‖x‖, norm_nonneg _, Eventually.of_forall fun _ i =>
    le_mul_of_one_le_right (norm_nonneg _) (discount_one hγ.le i)⟩

theorem Mild.norm (h : Mild l f) : Mild l (fun s i => ‖f s i‖) := by
  intro γ hγ
  obtain ⟨C,hC,he⟩ := h γ hγ
  exact ⟨C,hC,he.mono fun s hs i => (norm_norm _).le.trans (hs i)⟩

theorem Mild.mono (h : Mild l x) (he : ∀ᶠ s in l, ∀ i, ‖f s i‖ ≤ x s i) :
    Mild l f := by
  intro γ hγ
  obtain ⟨C,hC,hu⟩ := h γ hγ
  refine ⟨C,hC,?_⟩
  filter_upwards [hu,he] with s hs ht
  exact fun i => (ht i).trans ((Real.le_norm_self _).trans (hs i))

theorem Mild.add (h : Mild l f) (k : Mild l g) :
    Mild l (fun s i => f s i + g s i) := by
  intro γ hγ
  obtain ⟨C,hC,hu⟩ := h γ hγ
  obtain ⟨D,hD,hv⟩ := k γ hγ
  refine ⟨C+D,add_nonneg hC hD,?_⟩
  filter_upwards [hu,hv] with s hs ht
  intro i
  rw [add_mul]
  exact (norm_add_le _ _).trans (add_le_add (hs i) (ht i))

theorem Mild.mul (h : Mild l x) (k : Mild l y) :
    Mild l (fun s i => x s i * y s i) := by
  intro γ hγ
  obtain ⟨C,hC,hu⟩ := h _ (half_pos hγ)
  obtain ⟨D,hD,hv⟩ := k _ (half_pos hγ)
  refine ⟨C*D,mul_nonneg hC hD,?_⟩
  filter_upwards [hu,hv] with s hs ht
  intro i
  rw [norm_mul]
  refine (mul_le_mul (hs i) (ht i) (norm_nonneg _) (mul_nonneg hC (discount_pos _ _).le)).trans_eq ?_
  rw [mul_mul_mul_comm, discount, discount, ← Real.exp_add, ← add_mul, add_halves]

theorem Mild.next (h : Mild l f) : Mild l (fun s i => f s (i+1)) := by
  intro γ hγ
  obtain ⟨C,hC,hu⟩ := h γ hγ
  refine ⟨C*exp γ,mul_nonneg hC (exp_pos _).le,?_⟩
  filter_upwards [hu] with s hs
  intro i
  rw [mul_assoc]
  exact (hs _).trans (mul_le_mul_of_nonneg_left
    (discount_near hγ.le (show (i+1).natAbs ≤ i.natAbs+1 by omega)) hC)

theorem mild_prod {z : I → ι → ℤ → ℝ} {S : Finset I} (h : ∀ j ∈ S, Mild l (z j)) :
    Mild l (fun s i => ∏ j ∈ S, z j s i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa only [prod_empty] using Mild.const l (1:ℝ)
  | @insert j S hj ih =>
    simp only [prod_insert hj]
    exact (h j (mem_insert_self _ _)).mul (ih (fun i hi => h i (mem_insert_of_mem hi)))

theorem mild_sum {z : I → ι → ℤ → E} {S : Finset I} (h : ∀ j ∈ S, Mild l (z j)) :
    Mild l (fun s i => ∑ j ∈ S, z j s i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa only [sum_empty] using Mild.const l (0:E)
  | @insert j S hj ih =>
    simp only [sum_insert hj]
    exact (h j (mem_insert_self _ _)).add (ih (fun i hi => h i (mem_insert_of_mem hi)))

theorem Mild.fixed (h : Mild l f) (i : ℤ) :
    (fun s => f s i) =O[l] fun _ => (1:ℝ) := by
  obtain ⟨C,_,he⟩ := h 1 zero_lt_one
  apply IsBigO.of_bound (C*discount 1 i)
  filter_upwards [he] with s hs
  rw [norm_one,mul_one]
  exact hs i

theorem Mild.moving {a : ι → ℝ} {i : ι → ℤ} {D : ℝ} (h : Mild l f)
    (ha : PositiveScale l a) (hD : 0 ≤ D)
    (hi : ∀ᶠ s in l, ((i s).natAbs:ℝ) ≤ D * window a s) :
    Slow l a (fun s => f s (i s)) := by
  intro ε hε
  have hr : 0 < ε/(D+1) := by positivity
  obtain ⟨C,hC,he⟩ := h _ hr
  apply IsBigO.of_bound C
  filter_upwards [he,ha.large,hi] with s hs hu hv
  rw [Real.norm_of_nonneg (rate_pos _ _ _).le]
  refine (hs _).trans (mul_le_mul_of_nonneg_left ?_ hC)
  rw [discount, rate, neg_neg, Real.exp_le_exp]
  refine (mul_le_mul_of_nonneg_left hv hr.le).trans ?_
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (zero_le_one.trans hu)
  exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hr.le).trans_eq
    (div_mul_cancel₀ _ (by positivity))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Trajectory
