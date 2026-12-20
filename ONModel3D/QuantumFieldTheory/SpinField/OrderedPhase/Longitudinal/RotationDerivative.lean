module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Infrared.Generator
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Orthogonal
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-! Infinitesimal rotations of single-spin readings in longitudinal-zero/short.md,
line 9. The product and power rules apply to polynomial readings on the sphere
without choosing an extension to the ambient space. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal

open StatisticalMechanics.PhaseDiagram

variable {N : ℕ+} {B : Infrared.Generator N} {F G U V : Spin N → ℝ}

structure RotationDerivative (B : Infrared.Generator N) (F G : Spin N → ℝ) : Prop where
  continuous : Continuous F
  continuous_deriv : Continuous G
  deriv : ∀ (s : Spin N) (t : ℝ), HasDerivAt (fun r => F (rotateSpin (B.rotation r) s))
    (G (rotateSpin (B.rotation t) s)) t

namespace RotationDerivative

theorem const (B : Infrared.Generator N) (c : ℝ) :
    RotationDerivative B (fun _ => c) (fun _ => 0) :=
  ⟨continuous_const, continuous_const, fun _ t => hasDerivAt_const t c⟩

theorem coordinate (B : Infrared.Generator N) (i : Fin N) :
    RotationDerivative B (fun s => s.val i) (fun s => B.op s.val i) :=
  ⟨(EuclideanSpace.proj i).continuous.comp continuous_subtypeVal,
    (EuclideanSpace.proj i).continuous.comp (B.op.continuous.comp continuous_subtypeVal),
    fun s t => (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t
      (B.hasDerivAt_rotation t s.val)⟩

theorem congr_deriv (h : RotationDerivative B F G) (he : ∀ s, G s = V s) :
    RotationDerivative B F V :=
  funext he ▸ h

theorem add (h : RotationDerivative B F G) (h' : RotationDerivative B U V) :
    RotationDerivative B (fun s => F s + U s) (fun s => G s + V s) :=
  ⟨h.continuous.add h'.continuous, h.continuous_deriv.add h'.continuous_deriv,
    fun s t => (h.deriv s t).add (h'.deriv s t)⟩

theorem sub (h : RotationDerivative B F G) (h' : RotationDerivative B U V) :
    RotationDerivative B (fun s => F s - U s) (fun s => G s - V s) :=
  ⟨h.continuous.sub h'.continuous, h.continuous_deriv.sub h'.continuous_deriv,
    fun s t => (h.deriv s t).sub (h'.deriv s t)⟩

theorem neg (h : RotationDerivative B F G) :
    RotationDerivative B (fun s => -F s) (fun s => -G s) :=
  ⟨h.continuous.neg, h.continuous_deriv.neg, fun s t => (h.deriv s t).neg⟩

theorem smul (h : RotationDerivative B F G) (c : ℝ) :
    RotationDerivative B (fun s => c * F s) (fun s => c * G s) :=
  ⟨continuous_const.mul h.continuous, continuous_const.mul h.continuous_deriv,
    fun s t => (h.deriv s t).const_mul c⟩

theorem mul (h : RotationDerivative B F G) (h' : RotationDerivative B U V) :
    RotationDerivative B (fun s => F s * U s) (fun s => G s * U s + F s * V s) :=
  ⟨h.continuous.mul h'.continuous,
    (h.continuous_deriv.mul h'.continuous).add (h.continuous.mul h'.continuous_deriv),
    fun s t => (h.deriv s t).mul (h'.deriv s t)⟩

theorem pow (h : RotationDerivative B F G) (n : ℕ) :
    RotationDerivative B (fun s => F s ^ n) (fun s => (n : ℝ) * F s ^ (n-1) * G s) :=
  ⟨h.continuous.pow n, (continuous_const.mul (h.continuous.pow (n-1))).mul h.continuous_deriv,
    fun s t => (h.deriv s t).pow n⟩

end RotationDerivative
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal
end
