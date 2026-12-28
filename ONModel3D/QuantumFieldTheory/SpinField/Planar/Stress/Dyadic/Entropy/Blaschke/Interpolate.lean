module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Entropy.Blaschke.Factor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Entropy.Blaschke.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Entropy.Blaschke.Grid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Blaschke interpolation at finitely many real nodes

The cardinal function for a node is one there and zero at each of the
other nodes. Each inverse factor is controlled by the corresponding
reciprocal index difference.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Reverse.Blaschke

open Filter Metric
open scoped Topology

open Finset

def term (u : ℕ → ℝ) (i j : ℕ) (z : ℂ) : ℂ :=
  if i = j then 1 else factor (u j) z / factor (u j) (u i)

def cardinal (u : ℕ → ℝ) (N i : ℕ) (z : ℂ) : ℂ :=
  ∏ j ∈ range N, term u i j z

def interpolant (u : ℕ → ℝ) (N : ℕ) (F : ℂ → ℂ) (z : ℂ) : ℂ :=
  ∑ i ∈ range N, F (u i) * cardinal u N i z

variable {N i j : ℕ} {u : ℕ → ℝ} {F : ℂ → ℂ} {X M : ℝ}

theorem Nodes.cardinal_holo (h : Nodes N X u) (i : ℕ) :
    DifferentiableOn ℂ (cardinal u N i) half := by
  unfold cardinal
  refine DifferentiableOn.fun_finsetProd (f := term u i) fun j hj => ?_
  unfold term
  by_cases hij : i = j
  · simp only [ite_eq_left hij]
    exact differentiableOn_const _
  simp only [ite_eq_right hij]
  exact (factor_holo (h.pos j (mem_range.mp hj))).div_const _

theorem Nodes.cardinal_diag (h : Nodes N X u) (hi : i < N) :
    cardinal u N i (u i) = 1 := by
  refine prod_eq_one fun j hj => ?_
  by_cases hij : i = j
  · exact ite_eq_left hij
  have hj' := mem_range.mp hj
  exact (ite_eq_right hij).trans (div_self
    (factor_ne_zero (h.pos j hj') (h.pos i hi) (h.injective hi hj' hij)))

theorem cardinal_off {j : ℕ} (hj : j < N) (hne : i ≠ j) :
    cardinal u N i (u j) = 0 := by
  refine prod_eq_zero (mem_range.mpr hj) ?_
  rw [term, ite_eq_right hne, factor_zero, zero_div]

theorem Nodes.cardinal_le (h : Nodes N X u) (hX : 0 ≤ X)
    (hi : i < N) {z : ℂ} (hz : z ∈ half) :
    ‖cardinal u N i z‖ ≤ Real.exp (2 * X) := by
  rw [cardinal, norm_prod]
  apply cardinal_cost hX hi (fun _ => norm_nonneg _) (by simp [term])
  intro j hj hij
  have hui := h.pos i hi
  have huj := h.pos j hj
  have hne := factor_ne_zero huj hui (h.injective hi hj hij)
  have hp : 0 < |(i : ℝ) - j| := abs_pos.mpr (sub_ne_zero.mpr (by exact_mod_cast hij))
  rw [term, ite_eq_right hij, norm_div, div_le_iff₀ (norm_pos_iff.mpr hne)]
  refine (factor_lt_one huj hz).le.trans ?_
  rw [factor_real huj hui, div_mul_div_comm, le_div_iff₀ (mul_pos hp (add_pos hui huj)), one_mul]
  exact h.apart i hi j hj

theorem Nodes.interpolant_holo (h : Nodes N X u) (F : ℂ → ℂ) :
    DifferentiableOn ℂ (interpolant u N F) half :=
  DifferentiableOn.fun_sum (A := fun i z => F (u i) * cardinal u N i z)
    (u := range N) (fun i _ => (h.cardinal_holo i).const_mul _)

theorem Nodes.interpolant_node (h : Nodes N X u) (F : ℂ → ℂ) (hi : i < N) :
    interpolant u N F (u i) = F (u i) := by
  rw [interpolant, sum_eq_single_of_mem i (mem_range.mpr hi), h.cardinal_diag hi, mul_one]
  exact fun j _ hji => by rw [cardinal_off hi hji, mul_zero]

theorem Nodes.interpolant_le (h : Nodes N X u) (hX : 0 ≤ X)
    (hM : 0 < M) {H : ℝ} (hh : 2 * X + 2 * N ≤ H)
    (hf : ∀ i < N, ‖F (u i)‖ ≤ M * Real.exp (-H)) {z : ℂ} (hz : z ∈ half) :
    ‖interpolant u N F z‖ ≤ M * Real.exp (-(N : ℝ)) := by
  unfold interpolant
  refine (norm_sum_le _ _).trans ((sum_le_sum
    (g := fun _ => M * Real.exp (-H) * Real.exp (2 * X)) (fun i hi => ?_)).trans ?_)
  · rw [norm_mul]
    exact mul_le_mul (hf i (mem_range.mp hi)) (h.cardinal_le hX (mem_range.mp hi) hz)
      (norm_nonneg _) (by positivity)
  rw [sum_const, card_range, nsmul_eq_mul]
  have hn : (N : ℝ) ≤ Real.exp N :=
    (le_add_of_nonneg_right one_pos.le).trans (Real.add_one_le_exp _)
  refine (mul_le_mul_of_nonneg_right hn (by positivity)).trans ?_
  calc
    _ = M * Real.exp (N + (-H) + 2 * X) := by rw [Real.exp_add, Real.exp_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by linarith only [hh])) hM.le


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Reverse.Blaschke
end
