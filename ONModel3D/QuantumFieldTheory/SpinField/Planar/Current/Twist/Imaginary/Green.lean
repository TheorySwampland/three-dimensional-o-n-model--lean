module

public import ONModel3D.StatisticalMechanics.Susceptibility.Average.Step
public import ONModel3D.StatisticalMechanics.Susceptibility.Average.Spin
import ONModel3D.StatisticalMechanics.LayerBridge.Capacity.Mean

/-! The real transverse kernel is half the difference of two Fourier
readings. Subtraction removes the possibility of a stop at the field
vertex, even when the two physical labels coincide. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Imaginary

open StatisticalMechanics PhaseDiagram
open FixedCenter.Large.Plane (re_points im_points)
open NonGaussian.Bridge
open Susceptibility.Average Rotor Transfer
open LayerBridge.Capacity (mean_sub mean_const_mul)

variable {V E : Type} [Fintype V] [Fintype E] (R : Rotor V E)

abbrev K (x y : V) : ℝ := Stiffness.Slab.kernel (N := 2) 0 1 R.u R.v R.J R.f x y

def neutral (y x : V) : Reading V :=
  ⟨fun q => source R.graph (extend q) (some x) (some y),
    (continuous_source _ _ _).comp continuous_extend⟩

def green (y : V) : V → Reading V := neutral R y - R.pairMap y

theorem real_kernel (x y : V) :
    R.read (XY.evaluation x / XY.evaluation y) - R.mixed x y = 2 * K R x y := by
  let F := fun σ : V → Spin 2 => X x σ * X y σ + Y x σ * Y y σ
  let G := fun σ : V → Spin 2 => X x σ * X y σ - Y x σ * Y y σ
  have hF : R.read (XY.evaluation x / XY.evaluation y) = LeeYang.mean R.spin F := by
    rw [read_spin]
    refine congrArg _ (funext fun σ => ?_)
    change XY.re (XY.points V σ x / XY.points V σ y) = _
    rw [XY.real_div,re_points,re_points,im_points,im_points]
    rfl
  have hG : R.mixed x y = LeeYang.mean R.spin G := by
    rw [mixed,read_spin]
    refine congrArg _ (funext fun σ => ?_)
    change XY.re (XY.points V σ x * XY.points V σ y) = _
    rw [XY.real_mul,re_points,re_points,im_points,im_points]
    rfl
  have h₁ := (continuous_X x).mul (continuous_X y)
  have h₂ := (continuous_Y x).mul (continuous_Y y)
  rw [hF,hG,← mean_sub _ (show Continuous F from h₁.add h₂)
    (show Continuous G from h₁.sub h₂) R.continuous_spin,K,Stiffness.Slab.kernel,← mean_const_mul]
  refine congrArg _ (funext fun σ => ?_)
  simp only [F,G,Y]
  ring

theorem green_eq (x y : V) : green R y x 1 = R.Z 1 * (2 * K R x y) := by
  have he : response R.graph (extend 1) (some x) (some y) =
      R.read (XY.evaluation x / XY.evaluation y) := by
    rw [response,extend_some,extend_some,Pi.one_apply,Pi.one_apply,Real.sqrt_one,
      one_mul,one_mul, R.fourier_relative 1 _ (XY.evaluation x / XY.evaluation y)
        (fun _ => (div_div_div_cancel_right ..).symm),weaken_one]
  change source R.graph (extend 1) (some x) (some y) - R.P x y 1 = _
  rw [source_eq,he,P_eq,Pi.one_apply,Pi.one_apply,Real.sqrt_one,one_mul,one_mul,weaken_one,
    ← real_kernel, mul_sub]
  rfl

variable [DecidableEq V]

theorem neutral_step {q : V → ℝ} (hq : 0 ≤ q) (x y : V) :
    neutral R y x q = (if x = y then hold x R.vacuumMap q else 0) +
      (R.f x / 2 * hold x (R.sourceMap y) q + step R.base (neutral R y) x q) := by
  have h := source_step R.graph _ (extend_nonneg hq) (some x) (some y)
  have he (r : V → ℝ) : source R.graph (extend r) none (some y) = R.M y r := by
    rw [source_eq,response_comm,← source_eq]
    rfl
  rw [R.jump_split] at h
  simp only [← extend_update,extend_some,he,Option.some.injEq] at h
  rw [step_eval]
  exact h

theorem green_step {q : V → ℝ} (hq : 0 ≤ q) (x y : V) :
    green R y x q = (if x = y then hold x R.vacuumMap q else 0) +
      step R.base (green R y) x q := by
  rw [green,map_sub,Pi.sub_apply,Pi.sub_apply,ContinuousMap.sub_apply,ContinuousMap.sub_apply,
    neutral_step R hq]
  change _ - R.P x y q = _
  rw [R.double_step hq]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Imaginary
end
