module

public import ONModel3D.StatisticalMechanics.Cylinder.Frame.Section
public import ONModel3D.StatisticalMechanics.Cylinder.Shape.Normalization
import Mathlib.Tactic

/-! Angular kernels normalized in the uniform probability law of a spin. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Laplace

open Direction MeasureTheory
open scoped InnerProductSpace

variable {N : ℕ+}

def angular (t : ℝ) (e x : Spin N) : ℝ := Real.exp (t * (⟪e.val,x.val⟫_ℝ - 1))

def b (N : ℕ+) (t : ℝ) : ℝ := ∫ x, angular t (north N) x ∂sphereLaw N

def V (t : ℝ) (e x : Spin N) : ℝ := angular t e x / Real.sqrt (b N (2*t))

def overlap (t : ℝ) (e f : Spin N) := ∫ x, V t e x * V t f x ∂sphereLaw N

def kappa (ρ : ℝ) (r : ℕ) (L : ℕ+) : ℝ := 2 * ρ * L.val / r

theorem angular_pos (t : ℝ) (e x : Spin N) : 0 < angular t e x := Real.exp_pos _

theorem angular_north (t : ℝ) (x : Spin N) :
    angular t (north N) x = Real.exp (t * (x.val 0 - 1)) := by
  simp [angular,north,EuclideanSpace.inner_single_left]

theorem continuous_angular (t : ℝ) (e : Spin N) : Continuous (angular t e) :=
  (continuous_const.mul ((continuous_const.inner (𝕜 := ℝ)
    continuous_subtypeVal).sub continuous_const)).rexp

theorem integrable_angular (t : ℝ) (e : Spin N) : Integrable (angular t e) (sphereLaw N) :=
  (continuous_angular t e).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem b_pos (N : ℕ+) (t : ℝ) : 0 < b N t := by
  have hs : Function.support (angular t (north N)) = Set.univ :=
    Set.eq_univ_of_forall fun x => (angular_pos t (north N) x).ne'
  rw [b,integral_pos_iff_support_of_nonneg (fun x => (angular_pos _ _ x).le)
    (integrable_angular _ _),hs,measure_univ]
  exact zero_lt_one

theorem continuous_V (t : ℝ) (e : Spin N) : Continuous (V t e) :=
  (continuous_angular t e).div_const _

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Laplace
end
