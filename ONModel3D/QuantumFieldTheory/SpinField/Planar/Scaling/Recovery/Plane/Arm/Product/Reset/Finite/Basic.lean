module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Hole.Assembly.Single
import Mathlib.Tactic.Ring

/-! The two amplitudes share the same denominator, including on
zero-mass rows where both normalized coefficients vanish. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Product.Reset.Finite

open Finset MeasureTheory UniqueCFT.Entropy

variable {α : Type} {D X Z : Finset α}
    (μ : ProbabilityMeasure (α → Bool)) (hX : X ⊆ D) (hZ : Z ⊆ D)

def u (x : Pattern D) : ℝ := Hole.Assembly.single μ hX hZ x

theorem u_nonneg (x : Pattern D) : 0 ≤ u μ hX hZ x := Real.sqrt_nonneg _

variable [DecidableEq α] (Y : Finset α)

def v (x : Pattern D) : ℝ :=
  Hole.Assembly.single μ hX (sdiff_subset : D \ (X ∪ Y) ⊆ D) x

def clip (x : Pattern D) : ℝ := v μ hX Y x / (u μ hX hZ x + v μ hX Y x)

def factor (x : Pattern D) : ℝ := u μ hX hZ x / (u μ hX hZ x + v μ hX Y x)

theorem v_nonneg (x : Pattern D) : 0 ≤ v μ hX Y x := Real.sqrt_nonneg _

private theorem share_mem {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    a / b ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨div_nonneg ha (ha.trans hab), ?_⟩
  rcases (ha.trans hab).eq_or_lt with h | h
  · rw [← h, div_zero]
    exact zero_le_one
  · exact (div_le_one h).mpr hab

theorem clip_mem (x : Pattern D) : clip μ hX hZ Y x ∈ Set.Icc (0 : ℝ) 1 :=
  share_mem (v_nonneg μ hX Y x) (le_add_of_nonneg_left (u_nonneg μ hX hZ x))

theorem factor_mem (x : Pattern D) : factor μ hX hZ Y x ∈ Set.Icc (0 : ℝ) 1 :=
  share_mem (u_nonneg μ hX hZ x) (le_add_of_nonneg_right (v_nonneg μ hX Y x))

theorem clip_mul (x : Pattern D) :
    clip μ hX hZ Y x * u μ hX hZ x = factor μ hX hZ Y x * v μ hX Y x := by
  simp only [clip, factor, div_eq_mul_inv]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Product.Reset.Finite
end
