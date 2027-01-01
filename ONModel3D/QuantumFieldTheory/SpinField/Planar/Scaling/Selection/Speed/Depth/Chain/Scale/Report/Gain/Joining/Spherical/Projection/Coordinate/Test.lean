module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Initial.Normal.Positive
import Mathlib.Tactic.Positivity

/-! Each scalar component of the low-band query is a bounded
measurable test. In particular, identities on graph atoms extend
to the full space of normal measures. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

open Filter Finset Real
open scoped Topology Classical

open Critical Network Network.Flow
open Network.Flow.Slot (Mass)
open Network.Eliminate (low)
open Calibration.High (Supply)
open QFTInfra.Foundation (Point)
open Letter.Period.Magnetic Letter.Period.Magnetic.Initial
open Network.Flow.Slot (Local Line point)
open Calibration.High
open scoped Ring

namespace Coordinate

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} {Δ p d u : ℝ} {η : Wide} [FiniteDimensional ℝ (low Q Δ p)]
    (X : Supply κ Q Δ p d u η)

local notation "E" => Mass X.F u
local notation "U" => low Q Δ p
local notation "B" => X.F.ratio.val
local notation "W" => Table.Map X.F.Tone

open Network.Flow.Joint.Change (exterior exterior_apply)

theorem row :
    X.m.r = Slot.outer X.h.fit.one X.h.upper η X.o X.base := by
  rw [X.row]
  ext z i
  unfold Supply.base
  rw [exterior_apply,Slot.outer_apply,Slot.row,_root_.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [_root_.smul_apply,smul_eq_mul,mul_comm]

theorem tested (L : U →L[ℝ] ℝ) : Tested (fun x => L (X.m.Q x)) := by
  let T := ((X.m.a*B^3) • X.m.t)
  let K := (state T X.m.f X.m.g X.m.D).comp ((Slot.denominator X.F (B^3) X.m.v)⁻¹ʳ)
  let H := L.comp (-X.m.π.comp ((BoundedContinuousFunction.evalCLM ℝ (0:ℤ)).comp K))
  have ht := (Normal.feed X.h X.o X.base H).mul X.m.a
  have he : (fun x => L (X.m.Q x)) = fun x => X.m.a *
      H (Line.move 0 (Slot.outer X.h.fit.one X.h.upper η X.o X.base)
        (X.h.positive (Line.atom x))) := by
    funext x
    rw [← row X,← smul_eq_mul,← map_smul,← map_smul]
    rfl
  rw [he]
  exact ht

end Coordinate

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
