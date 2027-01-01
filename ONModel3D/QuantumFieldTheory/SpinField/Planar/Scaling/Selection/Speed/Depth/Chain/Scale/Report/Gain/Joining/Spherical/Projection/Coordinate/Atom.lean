module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coordinate.Test
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Cylinder.Read
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Report.Mass
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Orbit.Mass
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Commutation
import Mathlib.Tactic.Positivity

/-! Point verification can use the same atoms that enter the
renewal, including their arm compensation. Scalar vacuum
evaluation and internal sign reversal preserve testability. -/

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

open Mark (negative)
open Mark.Orbit (push pull)

theorem atomic {f g : E → ℝ} (hf : Tested f) (hg : Tested g)
    (he : ∀ w : Local X.F u, f (atom X.m.a η w) = g (atom X.m.a η w)) : f = g := by
  apply Tested.ext_point η hf hg
  intro w
  obtain ⟨L,hL⟩ := hf
  obtain ⟨R,hR⟩ := hg
  specialize he w
  simp only [hL,hR,atom,map_smul,_root_.smul_apply,smul_eq_mul] at he
  have hp := X.m.positive
  rw [hL,hR]
  exact mul_left_cancel₀ (by positivity : (X.m.a⁻¹)^count w.val.2 ≠ 0) he

theorem signed {f : E → ℝ} (h : Tested f) : Tested (fun x => f (push negative x)) := by
  obtain ⟨L,hL⟩ := h
  exact ⟨pull negative L,fun x => hL _⟩

def mass (v : W) : E →L[ℝ] ℝ := Cylinder.read X.h.fit.one X.h.upper η X.o v

theorem tested_mass (v : W) : Tested (mass X v) := ⟨_,fun _ => rfl⟩

theorem read_atom (w : Local X.F u) :
    mass X X.base (atom X.m.a η w) =
      Flow.reference (Equator.Rigid.normalizedKernel Q) Δ X.k X.F.protect B w.val := by
  rw [atom,map_smul,smul_eq_mul,mass,Cylinder.read_point,Supply.base,X.F.put_slice,
    X.stable η,Calibration.High.weight,← mul_assoc,← mul_pow,inv_mul_cancel₀ X.m.positive.ne',one_pow,one_mul]

theorem analytic (v : W) : AnalyticAt ℝ (mass X) v := Cylinder.analytic ..

end Coordinate

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
