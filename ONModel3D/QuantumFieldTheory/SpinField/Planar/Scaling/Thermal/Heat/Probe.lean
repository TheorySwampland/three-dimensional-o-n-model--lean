module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Definition
public import UniqueCFT.Analysis.Stencil.Taylor

/-! One-sided differences for the outer magnetic word and for the local
heat average in `heated/budget.md`. Both are measured on the positive
unit interval, so no information on smaller outer radii is needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat

open Set UniqueCFT.Stencil

/-- Only one fixed derivative bound is used for each finite difference. -/
structure Probe (n : ℕ) (D : ℝ) (f : ℝ → ℝ) : Prop where
  smooth : ContDiffOn ℝ ((n + 1 : ℕ) + 1) f (Icc 0 1)
  bound : ∀ x ∈ Icc (0 : ℝ) 1, ‖iteratedDerivWithin (n + 2) f (Icc 0 1) x‖ ≤ D

/-- The right derivative of a probe at zero. -/
def reading (f : ℝ → ℝ) : ℝ := derivWithin f (Icc 0 1) 0

variable {n : ℕ} {D A t : ℝ} {f : ℝ → ℝ}

/-- Apply the fixed stencil to the Taylor polynomial on the measured side.
Every node other than zero is at least one step away from zero. -/
theorem Probe.estimate (hf : Probe n D f) (ht : 0 < t)
    (ht' : ((n : ℝ) + 1) * t ≤ 1)
    (hs : ∀ x ∈ Icc (0 : ℝ) 1, x = 0 ∨ t ≤ x → |f x| ≤ A) :
    |reading f| ≤ t⁻¹ * (cost n * A) + errorCost n * D * t ^ (n+1) := by
  have hx (i : Fin (n+2)) : node n i * t ∈ Icc (0 : ℝ) 1 :=
    ⟨mul_nonneg (node_bounds n i).1 ht.le,
      (mul_le_mul_of_nonneg_right (node_bounds n i).2 ht.le).trans ht'⟩
  have hstep (i : Fin (n+2)) : node n i * t = 0 ∨ t ≤ node n i * t := by
    rcases Nat.eq_zero_or_pos i.val with hi | hi
    · left
      simp [node, hi]
    · exact Or.inr (le_mul_of_one_le_left ht.le (by unfold node; exact_mod_cast hi))
  have hD := (norm_nonneg _).trans (hf.bound 0 (left_mem_Icc.mpr zero_le_one))
  have he (i : Fin (n+2)) :
      ‖f (node n i * t) - taylorWithinEval f (n+1) (Icc 0 1) 0 (node n i * t)‖ ≤
        D * (((n : ℝ) + 1) * t) ^ (n+2) := by
    refine (taylor_mean_remainder_bound (n := n+1) hf.smooth (hx i) hf.bound).trans ?_
    rw [sub_zero]
    refine (div_le_self (mul_nonneg hD (pow_nonneg (hx i).1 _))
      (by exact_mod_cast Nat.factorial_pos (n+1))).trans ?_
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hx i).1
      (mul_le_mul_of_nonneg_right (node_bounds n i).2 ht.le) _) hD
  have hu := norm_slope (n := n) (f := fun x =>
    f x - taylorWithinEval f (n+1) (Icc 0 1) 0 x) ht he
  rw [slope_sub n t f (taylorWithinEval f (n+1) (Icc 0 1) 0), taylor n ht] at hu
  have hb := norm_slope (n := n) (f := f) ht fun i => by
    rw [Real.norm_eq_abs]
    exact hs _ (hx i) (hstep i)
  rw [reading, ← Real.norm_eq_abs]
  refine (norm_le_norm_add_norm_sub (slope n t f) (derivWithin f (Icc 0 1) 0)).trans ?_
  refine add_le_add hb (hu.trans_eq ?_)
  unfold errorCost
  rw [mul_pow, pow_succ t (n+1)]
  field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat
