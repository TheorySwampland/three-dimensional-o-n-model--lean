module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Wick.Weight

/-! Positivity and comparison with the unpenalized shell and open path. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Wick

open Finset Function MeasureTheory Filter Stiffness Stiffness.Predict Large.Wick Large.Radial
open LeeYang (prior)
open scoped InnerProductSpace Topology

variable {V : Type} [Fintype V] [DecidableEq V] {N : ℕ+}
  {J : V → V → ℝ} {h : V → SpinSpace N} {B : V → Matrix (Fin N) (Fin N) ℝ}

variable {g : (V → SpinSpace N) → ℝ}

omit [DecidableEq V] in
theorem mass_nonneg (hg : ∀ y, 0 ≤ g y) (r : V → ℝ) : 0 ≤ mass J h g r :=
  mul_nonneg (radius_nonneg r) (integral_nonneg fun _ => mul_nonneg (hg _) (Real.exp_pos _).le)

omit [DecidableEq V] in
theorem mass_pos (hc : Continuous g) (hg : ∀ y, 0 < g y)
    {r : V → ℝ} (hr : ∀ i, r i ≠ 0) : 0 < mass J h g r := by
  refine mul_pos (Finset.prod_pos fun x _ => pow_pos (abs_pos.mpr (hr x)) _) ?_
  have hj : Continuous fun σ : V → Spin N => joined (r, σ) :=
    continuous_joined.comp (continuous_const.prodMk continuous_id)
  have he (y) : g y * Real.exp (action J h y) = Real.exp (Real.log (g y) + action J h y) := by
    rw [Real.exp_add,Real.exp_log (hg y)]
  simp only [total,he]
  exact LeeYang.partition_pos (((hc.log (fun y => (hg y).ne')).add continuous_action).comp hj)

theorem through_nonneg (hJ : ∀ x y, 0 ≤ J x y) (hg : ∀ y, 0 ≤ g y) (i j : V) (r : V → ℝ) :
    0 ≤ through J h g i j r := by
  refine path_nonneg hJ (fun _ _ => ?_) _ _
  unfold Mark.pin
  split
  exacts [mass_nonneg hg _,le_rfl]

omit [DecidableEq V] in
theorem mass_le (hc : Continuous g) (hg : ∀ y, |g y| ≤ 1) (r : V → ℝ) :
    mass J h g r ≤ vacuum J h r := by
  rw [← one_mul (vacuum J h r)]
  exact (le_abs_self _).trans (abs_shell_le hc (fun _ => hg _))

theorem path_mono (hJ : ∀ x y, 0 ≤ J x y) {f g : V → (V → ℝ) → ℝ}
    (hf : ∀ i, Continuous (f i)) (hg : ∀ i, Continuous (g i)) (hfg : ∀ i r, f i r ≤ g i r)
    (i : V) (r : V → ℝ) : path J f i r ≤ path J g i r := by
  have ht (x) := (hg x).sub (hf x)
  have he := Mark.path_add (J := J) hf ht i r
  have hu : (fun x a => f x a + (g x a - f x a)) = g := by ext; ring
  have he' : path J g i r = path J f i r + path J (fun x a => g x a - f x a) i r :=
    (congrArg (fun U => path J U i r) hu.symm).trans he
  rw [he']
  exact le_add_of_nonneg_right (path_nonneg hJ
    (fun x a => sub_nonneg.mpr (hfg x a)) i r)

theorem through_le (hJ : ∀ x y, 0 ≤ J x y) (hc : Continuous g) (hg : ∀ y, |g y| ≤ 1)
    (i j : V) (r : V → ℝ) : through J h g i j r ≤ openPath J h i j r := by
  refine path_mono hJ (continuous_source hc j) (continuous_pin_vacuum j) ?_ i r
  intro x a
  unfold Mark.pin
  split
  exacts [mass_le hc hg a,le_rfl]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Wick
end
