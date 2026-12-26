module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Wick.Slot

/-! Nonzero radial moments and averaging a damped product using independent signs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Wick

open Finset Function MeasureTheory Filter Stiffness Stiffness.Predict Large.Wick Large.Radial
open LeeYang (prior)
open scoped InnerProductSpace Topology

variable {V : Type} [Fintype V] [DecidableEq V] {N : ℕ+}
  {J : V → V → ℝ} {h : V → SpinSpace N} {B : V → Matrix (Fin N) (Fin N) ℝ}

variable {d : V → ℝ} {τ : Type} [Fintype τ] [DecidableEq τ]
  {G : V × Fin N → V × Fin N → ℝ}

variable (hJ : ∀ x y, J x y = J y x) (hJ0 : ∀ x y, 0 ≤ J x y)
  (hd : ∀ y, rate J y < d y) (hB : ∀ x, (B x).PosSemidef)
include hJ hJ0 hd hB

omit [DecidableEq V] [Fintype τ] [DecidableEq τ] in
theorem positive (π : τ → V) (T : Finset τ) :
    0 < moment d π T (mass J h (weight B)) := by
  have hc : Continuous fun r : V → ℝ =>
      bell (fun y => -d y) r * (square π T r * mass J h (weight B) r) :=
    (continuous_bell _).mul ((continuous_square π T).mul (continuous_mass (continuous_weight B)))
  refine integral_pos_of_integrable_nonneg_ne_zero (x := fun _ => 1) hc
    (integrable_moment (tame_mass hB hJ hJ0) hd π T) (fun r => mul_nonneg (bell_pos _ r).le
      (mul_nonneg (prod_nonneg fun _ _ => sq_nonneg _)
        (mass_nonneg (fun y => (weight_pos B y).le) r))) ?_
  have h1 : square π T (fun _ => 1) = 1 := by simp [square]
  rw [h1,one_mul]
  exact (mul_pos (bell_pos _ _) (mass_pos (continuous_weight B) (weight_pos B)
    fun _ => one_ne_zero)).ne'

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Wick
end
