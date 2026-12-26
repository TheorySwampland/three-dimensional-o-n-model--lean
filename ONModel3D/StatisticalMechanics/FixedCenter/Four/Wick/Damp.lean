module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Wick.Control
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Gaussian.Damp

/-! The negative quadratic term leaves all unmarked growth estimates valid. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Wick

open Finset Function MeasureTheory Filter Stiffness Stiffness.Predict Large.Wick Large.Radial
open LeeYang (prior)
open scoped InnerProductSpace Topology

variable {V : Type} [Fintype V] [DecidableEq V] {N : ℕ+}
  {J : V → V → ℝ} {h : V → SpinSpace N} {B : V → Matrix (Fin N) (Fin N) ℝ}

def weight (B : V → Matrix (Fin N) (Fin N) ℝ) (y : V → SpinSpace N) :=
  Gaussian.damp B (flatten y)

omit [DecidableEq V] in
theorem weight_pos (B : V → Matrix (Fin N) (Fin N) ℝ) (y : V → SpinSpace N) :
    0 < weight B y := Gaussian.damp_pos B _

omit [DecidableEq V] in
theorem continuous_weight (B : V → Matrix (Fin N) (Fin N) ℝ) : Continuous (weight B) :=
  (Gaussian.continuous_damp B).comp (by unfold flatten; fun_prop)

variable (hB : ∀ x, (B x).PosSemidef)
include hB

omit [DecidableEq V] in
theorem weight_le (y : V → SpinSpace N) : |weight B y| ≤ 1 := by
  rw [abs_of_pos (weight_pos _ _)]
  exact Gaussian.damp_le_one hB _

variable (hJ : ∀ x y, J x y = J y x) (hJ0 : ∀ x y, 0 ≤ J x y)
include hJ hJ0

omit [DecidableEq V] in
theorem tame_mass : Tame (rate J) (mass J h (weight B)) := by
  classical
  refine (tame_vacuum (h := h) hJ hJ0).of_abs_le (continuous_mass (continuous_weight B)) ?_
  intro r
  rw [abs_of_nonneg (mass_nonneg (fun y => (weight_pos _ y).le) _),
    abs_of_nonneg (vacuum_nonneg _)]
  exact mass_le (continuous_weight B) (weight_le hB) r

theorem tame_through (i j : V) : Tame (rate J) (through J h (weight B) i j) := by
  refine (tame_openPath (h := h) hJ hJ0 i j).of_abs_le
    (continuous_through (continuous_weight B) _ _) ?_
  intro r
  rw [abs_of_nonneg (through_nonneg hJ0 (fun y => (weight_pos _ y).le) _ _ _),
    abs_of_nonneg (openPath_nonneg hJ0 _ _ _)]
  exact through_le hJ0 (continuous_weight B) (weight_le hB) i j r

omit [DecidableEq V] in
theorem tame_value {f : (V → SpinSpace N) → ℝ} (hf : Continuous f) {g : (V → ℝ) → ℝ}
    (ht : Tame (rate J) fun r => g r * vacuum J h r) (h0 : ∀ r, 0 ≤ g r)
    (hfg : ∀ r (σ : V → Spin N), |f (joined (r, σ))| ≤ g r) :
    Tame (rate J) (weighted J h (weight B) f) := by
  refine tame_shell_of_abs_le hJ hJ0 (hf.mul (continuous_weight B)) ht h0 fun r σ => ?_
  exact (abs_mul _ _).trans_le <| (mul_le_of_le_one_right (abs_nonneg _) (weight_le hB _)).trans
    (hfg r σ)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Wick
end
