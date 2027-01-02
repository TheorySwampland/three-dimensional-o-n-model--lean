module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Tower.Sample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Outlet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Basis

/-! Measure the actual readout at every chart pole. The chart price,
scale and scan are determined by the same real sample. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

namespace Coupling.Tower.Measurement

open Filter
open scoped Topology Classical Ring
open Network Network.Flow
open Network.Eliminate (low Label averaged)
open Network.Flow.Slot (Mass dimension)
open Calibration.High (Supply)
open Mark (negative)
open Mark.Orbit (push)
open Critical (Spacing)
open Critical.Interaction (UnitTwoPoint)
open Atlas (Cell)
open Registration
open Registration.Arm (Anchor)
open Letter.Period.Magnetic (N)
open Mixed (Graph)
open Equator.Rigid (normalizedKernel)

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} {Δ p d u : ℝ} {η θ : Wide} [FiniteDimensional ℝ (low Q Δ p)]
    {X : Supply κ Q Δ p d u η} {sp : Spectrum Q Δ}
    {F : Frame κ} {M : Model F} {K : ℝ} {s : Spacing}
    {n m b : ℕ} {o : F.Tables} {l : Grade.Gain F o} {book : Mark.Book κ}
    {C A : ℝ} {t : Grade.Raw l book θ C A Δ} {v : Table.Map X.F.Tone}

set_option maxRecDepth 4096
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 180000

local notation "E" => Mass X.F u
local notation "U" => low Q Δ p
local notation "G" => N Graph
local notation "W" => Carrier.Common E
local notation "S" => sectionMap X sp
local notation "τ₀" => (X.m.a*X.F.ratio.val^3)
local notation "H" => Patch.sizeFee F book θ C M

variable (w : Measurement X sp M K s t v m b)

include w in
theorem positive : 0 < b := by
  have h : 0 < (b:ℝ) := by rw [w.steps]; exact pow_pos F.ratio.property _
  exact_mod_cast h

include w in
theorem price : Arm.Conditions M τ₀ := by
  rw [w.record.price,← w.record.ratio]
  exact w.configured.price

def station (i : Cell n) : Patch.Station M Cell.center i H :=
  (w.configured.station t Cell.center i (Anchor.cell i)).choose

theorem read (i : Cell n) :
    (w.station i).read = fun g => g.value (Anchor.cell i).pole book t.L t.D F :=
  (w.configured.station t Cell.center i (Anchor.cell i)).choose_spec

include w in
theorem link (l₀ : Patch.Mesh M K n) : Patch.Link M K τ₀ s n b m :=
  ⟨w.configured.ready,w.configured.size,w.configured.geometry,w.price,l₀,w.steps,w.positive⟩

def outlet (l₀ : Patch.Mesh M K n) : Patch.Outlet M K τ₀ H s (n*b) :=
  (w.link l₀).outlet w.station w.small.1 w.small.2

include w in
theorem right (x : U) : X.m.Q (S x) = x := by
  obtain ⟨_,e,_,_,hc,hr⟩ := w.columns
  exact section_right X sp (low_sign sp e hc hr X (w.record.ends.symm.trans w.record.measured)) x

theorem natural (l₀ : Patch.Mesh M K n) : Natural S (lookup X (w.outlet l₀)) := by
  obtain ⟨_,e,_,_,hc,hr⟩ := w.columns
  exact outlet_natural X sp e (w.record.ends.symm.trans w.record.measured) hc hr
    (Grade.law_agrees _ _) (reference_similar sp) (invariant sp e hc hr) (reference_sign sp)
    w.record.measured w.sign t.right (w.link l₀) w.station w.read w.small.1 w.small.2

end Coupling.Tower.Measurement

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
