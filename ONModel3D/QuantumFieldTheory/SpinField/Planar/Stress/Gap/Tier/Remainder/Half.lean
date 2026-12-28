module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Grading.Rotation
public import Mathlib.Tactic.LinearCombination

/-! # The spin-two half turn in one coordinate plane

The rotation generator has weights zero, one and two in absolute
value. The half turn is the even interpolating polynomial on these
weights. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tier

open Grading (Action Form)

variable {E : Type} [AddCommGroup E] [Module ℝ E]

def half (A : Action E) (i : Fin 3) (x : E) : E :=
  x + (8/3:ℝ) • A.T i (A.T i x) +
    (2/3:ℝ) • A.T i (A.T i (A.T i (A.T i x)))

def Fifth (T : Module.End ℝ E) (x : E) : Prop :=
  T (T (T (T (T x)))) + (5:ℝ) • T (T (T x)) + (4:ℝ) • T x = 0

variable {A : Action E} {i : Fin 3} {x : E}

theorem half_negative (hp : Fifth (A.T i) x) (hs : half A i x = -x) :
    A.T i (A.T i x) = -x := by
  unfold half at hs
  unfold Fifth at hp
  have h₂ := congrArg (A.T i) (congrArg (A.T i) hs)
  have h₃ := congrArg (A.T i) hp
  simp only [map_add,map_smul,map_neg,map_zero] at h₂ h₃
  linear_combination (norm := module) (1/2:ℝ) • hs + (1/2:ℝ) • h₂ - (1/3:ℝ) • h₃

theorem half_positive (hp : Fifth (A.T i) x) (hs : half A i x = x) :
    A.T i (A.T i (A.T i x)) = (-4:ℝ) • A.T i x := by
  unfold half at hs
  unfold Fifth at hp
  have h₁ := congrArg (A.T i) hs
  simp only [map_add,map_smul] at h₁
  linear_combination (norm := module) hp - (3/2:ℝ) • h₁

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tier
end
