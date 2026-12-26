module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Window.Cluster
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Ordered.Bound
public import Mathlib.Order.Filter.Curry

/-! An end of the ordered-scale comparison is any ultrafilter of
positive real ratios tending to zero. A shape has two distinct
points away from the origin. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Weak

open Critical Scaling Scaling.Collision NonGaussian Filter QFTInfra.Foundation
open Estimate (Pair)
open Window (Bounded)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ α : ℝ}

structure End where
  path : Ultrafilter ℝ
  small : (path : Filter ℝ) ≤ 𝓝[>] (0:ℝ)

abbrev End.F (A : End) : Filter ℝ := A.path

def Safe (x : Pair) := x.1 ≠ x.2 ∧ x.1 ≠ 0 ∧ x.2 ≠ 0
abbrev Space := {x : Pair // Safe x}

abbrev System := End → Pair → Pair → ℝ

def first (ν : State) (z : UnitFn) (α : ℝ) : System :=
  fun A x y => limUnder A.F (fun t => Ordered.m ν z α t x y)

def join {ι κ : Type} (A : Ultrafilter ι) (B : Ultrafilter κ) : Ultrafilter (ι × κ) :=
  A.bind fun x => B.map (fun y => (x, y))

theorem coe_join {ι κ : Type} (A : Ultrafilter ι) (B : Ultrafilter κ) :
    (join A B : Filter (ι × κ)) = (A : Filter ι).curry (B : Filter κ) := rfl

theorem End.pos (A : End) : ∀ᶠ r in A.F, 0 < r := A.small self_mem_nhdsWithin

theorem End.zero (A : End) : Tendsto id A.F (𝓝 0) :=
  tendsto_id.mono_left (A.small.trans nhdsWithin_le_nhds)

theorem product_neBot {ι κ : Type} (A : Ultrafilter ι) (B : Ultrafilter κ) :
    ((A : Filter ι).curry (B : Filter κ)).NeBot := by rw [← coe_join]; infer_instance

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Weak
end
