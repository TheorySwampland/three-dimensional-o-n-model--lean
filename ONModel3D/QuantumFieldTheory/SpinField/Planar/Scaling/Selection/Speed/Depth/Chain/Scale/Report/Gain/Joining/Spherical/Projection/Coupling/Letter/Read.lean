module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Block
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Visible
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Micro.Vacuum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Column.Action
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Column.Polynomial

/-! Decode an actual low coordinate in the microscopic basis. The inverse
radial action and the singleton storage factor apply before the coefficients. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

namespace Coupling.Letter

open Network Network.Flow
open Network.Eliminate (low)
open Calibration.High (Supply)
open Registration (Model)
open Footprint (SeedPair)
open Atlas (Cell Resolution)
open Atlas.Column (Index)
open Mark.Orbit (push)
open scoped Classical

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} {Δ p d u σ₀ : ℝ} {η : Wide}
    [FiniteDimensional ℝ (low Q Δ p)] {F : Frame κ} {M : Model F}
    {X : Supply κ Q Δ p d u η} {t : Atlas.Column.Kit X.F u Δ η}
    {c : Atlas.Column.Selected X t} {sp : Spectrum Q Δ}
    (j : SeedPair M sp c σ₀) (k : ℕ) (s : Resolution) (N : ℕ)

local notation "U" => low Q Δ p
local notation "I" => Index Q Δ p
local notation "Y" => Cell (s.width N)
local notation "Z" => Fin (s.count N)
local notation "R" => Micro.action sp p j.scale
local notation "L" => (Atlas.number (s.width N))

set_option maxHeartbeats 1400000
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 180000

def discount (k : ℕ) := Real.exp (-(4*(k:ℝ)))

theorem cancel (k : ℕ) : Real.exp (4*(k:ℝ)) * discount k = 1 := by
  rw [discount,← Real.exp_add,add_neg_cancel,Real.exp_zero]

def input : U →L[ℝ] U := discount k • (R).symm.toContinuousLinearMap

def amount (a : I) := (c.coefficient a).comp (input j k)

def source : (Y → U) →L[ℝ] (Z → U) :=
  ContinuousLinearMap.pi (fun i => (input j k).comp (ContinuousLinearMap.proj (L i)))

def read : (Y → U) →ₗ[ℝ] (Z → I → ℝ) :=
  (c.coordinates s N).comp (source j k s N).toLinearMap

theorem input_eq (x : U) : input j k x = discount k • (R).symm x := rfl

theorem source_eq (x : Y → U) (i : Z) : source j k s N x i = input j k (x (L i)) := rfl

theorem read_eq (x : Y → U) (i : Z) (a : I) :
    read j k s N x i a = amount j k a (x (L i)) := rfl

theorem input_spin (x : U) :
    input j k (Coordinate.spin sp p x) = Coordinate.spin sp p (input j k x) := by
  rw [input_eq,input_eq,map_smul]
  refine congrArg (discount k • ·) ((R).injective ?_)
  rw [← Micro.spin sp p j.scale,ContinuousLinearEquiv.apply_symm_apply,
    ContinuousLinearEquiv.apply_symm_apply]

theorem read_spin
    (h : ∀ x : Slot.Mass X.F u, X.m.Q (push Mark.negative x) = Coordinate.spin sp p (X.m.Q x))
    (x : Y → U) (i : Z) (a : I) :
    read j k s N (Projection.bundle (fun _ => Coordinate.spin sp p) x) i a =
      c.sign a * read j k s N x i a := by
  change c.coefficient a (input j k (Coordinate.spin sp p (x (L i)))) =
    c.sign a * c.coefficient a (input j k (x (L i)))
  rw [input_spin,c.parity _ h]

end Coupling.Letter

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
