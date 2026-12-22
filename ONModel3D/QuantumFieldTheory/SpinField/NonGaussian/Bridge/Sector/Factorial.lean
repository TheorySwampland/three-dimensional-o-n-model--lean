module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Graph
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.Algebra.Order.Floor

/-! A factorial bound on the weight left after finitely many jumps.
Each jump consumes a positive interval of the remaining time. Integrating
over this interval gives a factor `1 / (n + 1)`, as in the time-density
estimate following (3) of `os/vector/suffix.md`. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge

open Filter
open scoped Topology

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] (g : Graph I E)

namespace Graph

/-- Largest total jump rate. Including zero allows an empty vertex set. -/
def maxRate : ℝ :=
  (insert 0 (Finset.univ.image fun a => ∑ j, g.jump a j)).max'
    ⟨0,Finset.mem_insert_self _ _⟩

theorem maxRate_nonneg : 0 ≤ g.maxRate :=
  Finset.le_max' _ _ (Finset.mem_insert_self _ _)

theorem sum_jump_le (a : I) : (∑ j, g.jump a j) ≤ g.maxRate :=
  Finset.le_max' _ _ (Finset.mem_insert_of_mem
    (Finset.mem_image_of_mem (fun i => ∑ j, g.jump i j) (Finset.mem_univ a)))

theorem maxRate_le {L : ℝ} (hL : 0 ≤ L) (h : ∀ a, (∑ j, g.jump a j) ≤ L) :
    g.maxRate ≤ L := by
  apply Finset.max'_le
  intro x hx
  rcases Finset.mem_insert.mp hx with rfl | hx
  · exact hL
  · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    exact h i

end Graph

/-- Majorant after `n` uncompleted jumps, for a terminal reading bounded by `C`. -/
def tailBound (C : ℝ) (n : ℕ) (q : I → ℝ) : ℝ :=
  C * (g.maxRate * ∑ i, q i) ^ n / n.factorial

@[simp] theorem tailBound_zero (C : ℝ) (q : I → ℝ) : tailBound g C 0 q = C := by
  simp [tailBound]

theorem continuous_tailBound (C : ℝ) (n : ℕ) : Continuous (tailBound g C n) :=
  (continuous_const.mul ((continuous_const.mul
    (continuous_finsetSum _ fun i _ => continuous_apply i)).pow n)).div_const _

theorem tailBound_nonneg {C : ℝ} (hC : 0 ≤ C) (n : ℕ) {q : I → ℝ} (hq : 0 ≤ q) :
    0 ≤ tailBound g C n q :=
  div_nonneg (mul_nonneg hC (pow_nonneg
    (mul_nonneg g.maxRate_nonneg (Finset.sum_nonneg fun i _ => hq i)) n)) (Nat.cast_nonneg _)

theorem tendsto_tailBound (C : ℝ) (q : I → ℝ) :
    Tendsto (fun n => tailBound g C n q) atTop (𝓝 0) :=
  FloorSemiring.tendsto_mul_pow_div_factorial_sub_atTop C (g.maxRate * ∑ i, q i) 0

private theorem integral_sum_pow {q : I → ℝ} (hq : 0 ≤ q) (a : I) (n : ℕ) :
    (∫ t in (0 : ℝ)..q a, (∑ i, Function.update q a t i) ^ n) ≤
      (∑ i, q i) ^ (n + 1) / ((n : ℝ) + 1) := by
  let s := ∑ i ∈ Finset.univ.erase a, q i
  have hs : 0 ≤ s := Finset.sum_nonneg fun i _ => hq i
  have he : q a + s = ∑ i, q i := Finset.add_sum_erase _ _ (Finset.mem_univ _)
  have hu (t : ℝ) : (∑ i, Function.update q a t i) = t + s := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a),Function.update_self]
    refine congrArg (t + ·) ?_
    exact Finset.sum_congr rfl fun i hi => Function.update_of_ne (Finset.mem_erase.mp hi).1 _ _
  simp_rw [hu]
  rw [intervalIntegral.integral_comp_add_right (fun t : ℝ => t ^ n),zero_add,he,integral_pow]
  exact div_le_div_of_nonneg_right (sub_le_self _ (pow_nonneg hs _)) (by positivity)

theorem tailBound_step {C : ℝ} (hC : 0 ≤ C) (n : ℕ) {q : I → ℝ} (hq : 0 ≤ q) (a : I) :
    (∑ j, g.jump a j * ∫ t in (0 : ℝ)..q a, tailBound g C n (Function.update q a t)) ≤
      tailBound g C (n + 1) q := by
  have hs : 0 ≤ ∑ i, q i := Finset.sum_nonneg fun i _ => hq i
  have hL := g.maxRate_nonneg
  have hr : 0 ≤ ∑ j, g.jump a j := Finset.sum_nonneg fun j _ => g.jump_nonneg a j
  rw [← Finset.sum_mul]
  simp only [tailBound,mul_pow,← mul_assoc C,intervalIntegral.integral_div,
    intervalIntegral.integral_const_mul]
  have hb := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (integral_sum_pow hq a n) (show 0 ≤ C * g.maxRate ^ n by positivity))
    (show 0 ≤ (n.factorial : ℝ) by positivity)
  refine (mul_le_mul_of_nonneg_left hb hr).trans ?_
  refine (mul_le_mul_of_nonneg_right (g.sum_jump_le a) (by positivity)).trans_eq ?_
  rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,pow_succ g.maxRate,← div_div]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge
end
