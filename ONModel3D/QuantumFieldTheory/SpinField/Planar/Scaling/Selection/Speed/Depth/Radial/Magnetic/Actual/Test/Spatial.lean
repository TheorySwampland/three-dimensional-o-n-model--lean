module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Test.Block
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A polynomial bound on arbitrary bounded finite tests gives a
single bound on the whole test dual, with no count of the words. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Test

open Filter Reference Meet Meet.Reading Finset

variable {A : Type} [Fintype A] [TopologicalSpace A] [DiscreteTopology A] [Nonempty A]
    {d e : Dual A} {a : ℕ} {C D : ℝ}

def Spatial (d : Dual A) (a : ℕ) (C : ℝ) : Prop :=
  ∀ n : ℕ, ‖block d n‖ ≤ C * (1 + (n : ℝ)) ^ a

theorem Spatial.of_unit (hC : 0 ≤ C)
    (h : ∀ (n : ℕ) (f : (↥(cubes.box n) → A) → ℝ), (∀ x, |f x| ≤ 1) →
      |d ((tests A).expand (cubes.box n) f)| ≤ C * (1 + (n : ℝ)) ^ a) :
    Spatial d a C := by
  intro n
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
  intro f hf
  rw [block_apply,Real.norm_eq_abs]
  exact h n f fun x => (Real.norm_eq_abs _).symm.le.trans ((norm_le_pi_norm f x).trans_eq hf)

theorem Spatial.nonneg (h : Spatial d a C) : 0 ≤ C := by
  simpa only [Nat.cast_zero,add_zero,one_pow,mul_one] using (norm_nonneg _).trans (h 0)

theorem Spatial.sub (h : Spatial d a C) (g : Spatial e a D) : Spatial (d-e) a (C+D) := by
  intro n
  rw [add_mul]
  change ‖block d n - block e n‖ ≤ _
  exact (norm_sub_le _ _).trans (add_le_add (h n) (g n))

theorem Spatial.bound (h : Spatial d a C) (n : ℕ) :
    portion d n ≤ C * 2 ^ a * ((1 + (n : ℝ)) ^ a / weight n) := by
  rw [portion,← mul_div_assoc, mul_assoc C,← mul_pow]
  refine div_le_div_of_nonneg_right ((h (n+1)).trans ?_) (weight_pos _).le
  rw [Nat.cast_add,Nat.cast_one]
  apply mul_le_mul_of_nonneg_left _ h.nonneg
  exact pow_le_pow_left₀ (by positivity) (by linarith only [Nat.cast_nonneg (α := ℝ) n]) _

theorem Spatial.summable (h : Spatial d a C) : Summable (portion d) :=
  Summable.of_nonneg_of_le (portion_nonneg d) h.bound ((Test.summable a).mul_left _)

def factor (a : ℕ) := 1 + 2 ^ a * cost a

theorem factor_nonneg (a : ℕ) : 0 ≤ factor a :=
  add_nonneg zero_le_one (mul_nonneg (by positivity) (cost_nonneg _))

theorem Spatial.norm (h : Spatial d a C) : ‖d‖ ≤ factor a * C := by
  have h₀ : ‖block d 0‖ ≤ C := by simpa using h 0
  refine (norm_bound h.summable).trans ((add_le_add h₀ (h.summable.tsum_le_tsum h.bound
    ((Test.summable a).mul_left _))).trans_eq ?_)
  rw [(Test.summable a).tsum_mul_left,factor,cost]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Test
end
