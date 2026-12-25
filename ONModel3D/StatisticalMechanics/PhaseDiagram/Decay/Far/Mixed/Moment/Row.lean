module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Constant.Row
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Settle.Result
public import Mathlib.Analysis.Complex.ExponentialBounds

/-! A table of nonnegative windows is at most the exponential mass with the
sum of all opposite windows. Each of the permutations is retained, even when
there are repeated windows. The row bound then costs a sum of responses. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Mixed

open Filter Finset MeasureTheory
open Duration (Window window windowed continuous_window)
open Threshold (BoundaryState)
open scoped Topology ComplexConjugate

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)} {β : ℝ}
open Duration (slot slot_apply two windowed_nonneg)
open Decay.Graph.State (mass)

variable {P M : Multiset Window} {U : Window}

/-- Sum out a slot over all labels of a multiset. -/
theorem slot_sum (P M S : Multiset Window) :
    windowed i j ν P (S.sum ::ₘ M) = (S.map fun g => windowed i j ν P (g ::ₘ M)).sum := by
  simp only [← slot_apply, map_multiset_sum]

theorem slot_mono (h : BoundaryState β ν) (hij : i ≠ j) (hP : ∀ f ∈ P, 0 ≤ f)
    (hM : ∀ f ∈ M, 0 ≤ f) {u v : Window} (huv : u ≤ v) :
    windowed i j ν P (u ::ₘ M) ≤ windowed i j ν P (v ::ₘ M) := by
  have h1 := windowed_nonneg h hij hP
    (Multiset.forall_mem_cons.mpr ⟨sub_nonneg.mpr huv, hM⟩)
  rw [← slot_apply, map_sub, slot_apply, slot_apply] at h1
  exact sub_nonneg.mp h1

theorem replace_sum (h : BoundaryState β ν) (hij : i ≠ j) (hP : ∀ f ∈ P, 0 ≤ f)
    (hU : 0 ≤ U) (n : ℕ) (S M : Multiset Window) (hS : ∀ f ∈ S, 0 ≤ f)
    (hM : ∀ f ∈ M, 0 ≤ f) (hs : S.sum ≤ U) (hn : S.card = n) :
    n.factorial * windowed i j ν P (S + M) ≤ windowed i j ν P (Multiset.replicate n U + M) := by
  classical
  induction n generalizing S M with
  | zero => simp [Multiset.card_eq_zero.mp hn]
  | succ n ih =>
    let L := Multiset.replicate n U + M
    let b := n.factorial * windowed i j ν P (S + M)
    have hL : ∀ f ∈ L, 0 ≤ f := fun f hf => by
      rcases Multiset.mem_add.mp hf with hf | hf
      exacts [Multiset.eq_of_mem_replicate hf ▸ hU, hM f hf]
    have h₀ (f : Window) (hf : f ∈ S) : b ≤ windowed i j ν P (f ::ₘ L) := by
      have hb : (S.erase f).sum ≤ U := by
        have h1 : f + (S.erase f).sum = S.sum := by rw [← Multiset.sum_cons, Multiset.cons_erase hf]
        exact le_trans (le_add_of_nonneg_left (hS f hf)) (h1.trans_le hs)
      have h1 := ih (S.erase f) (f ::ₘ M)
        (fun g hg => hS g (Multiset.mem_of_le (Multiset.erase_le _ _) hg))
        (Multiset.forall_mem_cons.mpr ⟨hS f hf, hM⟩) hb
        (by rw [Multiset.card_erase_of_mem hf, hn]; rfl)
      rw [Multiset.add_cons, ← Multiset.cons_add, Multiset.cons_erase hf, Multiset.add_cons] at h1
      exact h1
    have h1 := Multiset.sum_map_le_sum_map (s := S) (fun _ => b)
      (fun f => windowed i j ν P (f ::ₘ L)) h₀
    rw [Multiset.map_const', Multiset.sum_replicate, nsmul_eq_mul, hn, ← slot_sum] at h1
    rw [Nat.factorial_succ, Nat.cast_mul, mul_assoc, Multiset.replicate_succ, Multiset.cons_add]
    exact h1.trans (slot_mono h hij hP hL hs)

/-- The factorial in the exponential mass pays for the labelled permutations. -/
theorem table_mass (h : BoundaryState β ν) (hij : i ≠ j) (hP : ∀ f ∈ P, 0 ≤ f)
    (hM : ∀ f ∈ M, 0 ≤ f) (hU : 0 ≤ U) (hs : M.sum ≤ U) (hc : P.card = M.card) :
    windowed i j ν P M ≤ mass i j ν U P := by
  have h1 := replace_sum h hij hP hU M.card M 0 hM (by simp) hs rfl
  rw [add_zero, add_zero] at h1
  rw [mass, hc, le_div_iff₀ (by positivity), mul_comm]
  exact h1

theorem response_product (h : BoundaryState β ν) (hij : i ≠ j) (hP : ∀ f ∈ P, 0 ≤ f)
    (hM : ∀ f ∈ M, 0 ≤ f) (hc : P.card = M.card) :
    windowed i j ν P M ≤ (P.map fun f => two i j ν f M.sum).prod :=
  (table_mass h hij hP hM (Multiset.sum_nonneg hM) le_rfl hc).trans
    (Constant.mass_le h hij (Multiset.sum_nonneg hM) _ hP)

/-- Powers arising from a sum of responses cost at most one factorial. -/
theorem count_power (n : ℕ) : (n : ℝ) ^ n ≤ (n.factorial : ℝ) * 3 ^ n := by
  have h := Real.pow_div_factorial_le_exp n (by positivity) n
  rw [mul_comm, ← div_le_iff₀ (by positivity)]
  exact h.trans ((show Real.exp (n : ℝ) = Real.exp 1 ^ n by rw [← Real.exp_natCast_mul, mul_one]).trans_le
    (pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_d9]) n))

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Mixed
end
