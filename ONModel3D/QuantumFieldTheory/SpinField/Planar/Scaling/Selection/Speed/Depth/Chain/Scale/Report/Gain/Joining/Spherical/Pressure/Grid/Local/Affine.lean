module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Local.Spatial
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul

/-! Separate affine dependence survives differentiation. Directions
outside the visited support vanish, including at nonzero inputs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Local

open Finset Reference Atlas Pressure.Geometry
open Spherical.Projection (Canvas height rate)
open Real (exp)
open scoped Classical

variable {n b : ℕ} {A : ℝ} {ha : 0 ≤ A} {ξ₀ τ r B R C : ℝ}
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 760000
set_option synthInstance.maxHeartbeats 120000

variable {I : Type} [Fintype I] [DecidableEq I] {s : Finset I}
    {f : (I → U) → W} {D : (I → U) → (I → U) →L[ℝ] W}

open Filter
open scoped Topology

def Separate (f : (I → U) → W) : Prop :=
  ∀ (x : I → U) (i : I) (v : U) (r : ℝ),
    f (x+r • (Pi.single i v : I → U)) = f x+r • (f (x+(Pi.single i v : I → U))-f x)

variable (hd : ∀ x, HasFDerivAt f (D x) x)

include hd

omit [DecidableEq I] in
theorem along (x v : I → U) : HasDerivAt (fun r : ℝ => f (x+r • v)) (D x v) 0 := by
  have h := ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x
  rw [one_smul] at h
  exact (hd x).comp_hasDerivAt_of_eq 0 h (by simp)

theorem Separate.single (hf : Separate f) (x : I → U) (i : I) (v : U) :
    D x ((Pi.single i v : I → U)) = f (x+(Pi.single i v : I → U))-f x := by
  have hh := ((hasDerivAt_id' (0:ℝ)).smul_const (f (x+(Pi.single i v : I → U))-f x)).const_add (f x)
  rw [one_smul] at hh
  exact (along hd x _).unique (hh.congr_of_eventuallyEq (.of_forall (hf x i v)))

theorem Separate.derivative (hf : Separate f) : Separate D := by
  intro x i v r
  apply ContinuousLinearMap.ext
  intro y
  have hi := along hd x y
  have hh := hi.add (((along hd (x+(Pi.single i v : I → U)) y).sub hi).const_smul r)
  refine (along hd (x+r • (Pi.single i v : I → U)) y).unique (hh.congr_of_eventuallyEq ?_)
  refine .of_forall fun t => ?_
  change f (x+r • (Pi.single i v : I → U)+t • y) =
    f (x+t • y) + r • (f (x+(Pi.single i v : I → U)+t • y)-f (x+t • y))
  rw [add_right_comm x (r • (Pi.single i v : I → U)),add_right_comm x ((Pi.single i v : I → U)),hf (x+t • y) i v r]

omit [DecidableEq I] in
theorem Depends.derivative (hf : Depends s f) : Depends s D := by
  intro x y hxy
  apply ContinuousLinearMap.ext
  intro v
  refine (along hd x v).unique ((along hd y v).congr_of_eventuallyEq ?_)
  refine .of_forall fun t => hf _ _ ?_
  intro i hi
  change x i + _ = y i + _
  rw [hxy hi]

omit [DecidableEq I] in
theorem Depends.direction (hf : Depends s f) (x : I → U) : Depends s (D x) := by
  intro v w h
  refine (along hd x v).unique ((along hd x w).congr_of_eventuallyEq ?_)
  refine .of_forall fun t => hf _ _ ?_
  intro i hi
  change x i + t • v i = x i + t • w i
  rw [h hi]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Local
end
