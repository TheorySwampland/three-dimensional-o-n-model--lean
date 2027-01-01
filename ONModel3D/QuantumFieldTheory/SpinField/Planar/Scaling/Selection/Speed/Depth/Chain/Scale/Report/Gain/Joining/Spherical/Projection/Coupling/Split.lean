module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Lookup
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coordinate.Sign

/-! Average the ordinary section with its internal spin conjugate.
This gives a common equivariant choice for the graph packets
without changing the low projection. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

namespace Coupling

open Network Network.Flow
open Registration
open Atlas (Cell)
open Mixed (Graph)
open Letter.Period.Magnetic (N)
open Network.Flow.Slot (Mass)
open Network.Eliminate (low)
open Calibration.High (Supply)
open Critical (Spacing)
open Mark (negative)
open Mark.Orbit (push)
open scoped Classical

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} {Δ p d u : ℝ} {η : Wide} [FiniteDimensional ℝ (low Q Δ p)]
    {F : Frame κ} {M : Model F} {K τ H : ℝ} {s : Spacing} {n b m : ℕ}
    (X : Supply κ Q Δ p d u η)

local notation "W" => Carrier.Common (Mass X.F u)
local notation "U" => low Q Δ p
local notation "E" => Mass X.F u

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

variable (sp : Spectrum Q Δ)

def sectionMap : U →L[ℝ] E :=
  (1/2:ℝ) • (X.m.S + (push negative).comp (X.m.S.comp (Coordinate.spin sp p)))

theorem section_apply (y : U) :
    sectionMap X sp y = (1/2:ℝ) •
      (X.m.S y + push negative (X.m.S (Coordinate.spin sp p y))) := rfl

theorem section_spin (y : U) :
    push negative (sectionMap X sp y) = sectionMap X sp (Coordinate.spin sp p y) := by
  rw [section_apply,map_smul,map_add,Coordinate.twice,section_apply,Coordinate.spin_twice]
  exact congrArg ((1/2:ℝ) • ·) (add_comm _ _)

theorem section_right (hs : ∀ x : E, X.m.Q (push negative x) = Coordinate.spin sp p (X.m.Q x))
    (y : U) : X.m.Q (sectionMap X sp y) = y := by
  rw [section_apply,map_smul,map_add,hs,X.m.project_S,X.m.project_S,Coordinate.spin_twice,
    ← two_smul ℝ y,smul_smul,one_div,inv_mul_cancel₀ (by norm_num : (2:ℝ) ≠ 0),one_smul]

end Coupling

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
