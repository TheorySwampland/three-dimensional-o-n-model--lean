module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Index
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Motion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Word.Motion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Split.Radial.Bump
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation.Bump
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Magnetic.Rotation

/-! The reconstructed real moments give rigid motion invariance of
magnetic words along each tail. A repeated-window limit consequently
depends only on the separation up to orthogonal transformations. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return

open Critical Critical.Interaction Collision NonGaussian.Harmonic Filter QFTInfra.Foundation
open Critical.Rotation (productTest_apply moment_product)
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (rotationPointEquiv rotationRealTestCLM rotationRealTestCLM_apply
    shiftProbe shiftProbe_apply)
open FirstZero.Return (Tail)
open Split (bump bump_at bump_concentrates concentrates_of_bumps)
open scoped Topology

variable {μ : FieldLaw 2} {Q : Matrix (Fin 3) (Fin 3) ℝ}

variable {ν : Path} {S : LatticeFamily} {z : UnitFn} {U : Tail}

section
variable (h : Snapshot ν S z μ U)
include h

theorem Snapshot.moment_motion (hQ : Q.transpose * Q = 1) (a : Point 2) (f g : List RealTest) :
    moment μ (f.map fun p => shiftProbe a (rotationRealTestCLM Q hQ p))
      (g.map fun p => shiftProbe a (rotationRealTestCLM Q hQ p)) = moment μ f g :=
  FirstZero.Orbit.moment_motion h.regular.products h.reconstructs hQ a f g

theorem Snapshot.moment_translate (a : Point 2) (f g : List RealTest) :
    moment μ (f.map (shiftProbe a)) (g.map (shiftProbe a)) = moment μ f g :=
  FirstZero.Orbit.moment_translate h.regular.products h.reconstructs a f g

theorem Snapshot.rigid {k : ℕ} {x y : Point 2} {c d : ℝ} (hQ : Q.transpose * Q = 1)
    (hc : RepeatLimit μ k x y c) (hd : RepeatLimit μ k (Q.mulVec (x-y)) 0 d) : c = d := by
  let move (f : RealTest) := shiftProbe y (rotationRealTestCLM Q hQ f)
  let C := ‖(rotationPointEquiv Q hQ).symm.toContinuousLinearMap‖
  have hr : Tendsto (fun j => C * Rotation.radius j) atTop (𝓝 0) := by
    simpa only [mul_zero] using Rotation.radius_tendsto.const_mul C
  have hf (w : Point 2) :
      Concentrates (fun j => move (bump (Q.mulVec (w-y)) j)) w := by
    refine concentrates_of_bumps hr fun j => ?_
    simpa only [sub_add_cancel] using
      (Magnetic.rotated hQ (bump_at (Q.mulVec (w-y)) j)).shift y
  have hg : Concentrates (fun j => move (bump 0 j)) y := by
    simpa only [sub_self, Matrix.mulVec_zero] using hf y
  refine tendsto_nhds_unique_of_eventuallyEq (hc _ _ (hf x) hg)
    (hd _ _ (bump_concentrates _) (bump_concentrates _)) (Eventually.of_forall fun j => ?_)
  simpa only [List.map_replicate, repeated, move] using congrArg Complex.re
    (h.moment_motion hQ y (List.replicate k (bump (Q.mulVec (x-y)) j))
      (List.replicate k (bump 0 j)))

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return
