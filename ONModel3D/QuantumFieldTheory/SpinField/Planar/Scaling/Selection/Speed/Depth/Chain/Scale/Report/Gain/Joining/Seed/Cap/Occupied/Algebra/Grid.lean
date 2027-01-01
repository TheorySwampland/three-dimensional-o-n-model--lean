module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Algebra.Board
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Draw.Transition

/-! On real inputs the new letters in the two-choice transition
are the priced real assignments. The atom values of the old board
are its actual supported coordinates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Interpret

open Finset Reference Translation.Vacuum Network.Flow
open Spherical.Pressure
open Spherical.Pressure.Geometry (Anchor)
open Spherical.Pressure.Grid (Body canvas)
open Acceleration.Scalar (Hull embed)
open scoped Classical

local notation "Common₀" => Spherical.Projection.Carrier.Common

variable {n b : ℕ} {A : ℝ} {ha : 0 ≤ A}
    {κ E U : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U] {F : Frame κ} {M : Spherical.Projection.Registration.Model F}
    {c D B p δ R Z H L C : ℝ} {k : ℕ}
    (x : Grid.Record (n*b) ha (Common₀ E)) (y : Grid.Record n ha (Common₀ E))
    {w : Cost.Stage M E U n b ha c D B} (a : Bool → Anchor (n*b))
    (q : Grid.Terms w k p δ R Z H L C)
    (m : Cost.Gauge (canvas (n*b) ha) (Common₀ E) (Common₀ E) k b p c D H)
    (he : x.Even m)
    {v : Body (n*b) ha (Common₀ E)}
    {T : Type} [CommRing T] [Algebra ℝ T] (z : Grid.Letters (n*b) (Common₀ E) → T)

set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 160000

def packet (v : Body (n*b) ha (Common₀ E)) (j : Grid.Cluster (n*b)) :=
  embed _ (Spherical.Projection.Carrier.extra b p D • q.assigned x y a m he v j)

def placed (v : Body (n*b) ha (Common₀ E)) (z : Grid.Letters (n*b) (Common₀ E) → T) :=
  label x.board z (packet x y a q m he v)

omit [CommRing T] [Algebra ℝ T] in
theorem original_at {i : Finset (Spherical.Atlas.Cell (n*b))} (hi : i ∈ x.layer.S) :
    first x.board z v i = z (.inl ⟨i,embed _ (Grid.Record.coordinate i v)⟩) :=
  congrArg z (x.input i hi v)

variable [CompleteSpace E]

theorem packet_at (hv : ‖v‖ ≤ R+R) (j) (hj : j ∈ (Grid.Draw.registration x y w a).domain) :
    let l := q.paired x y a m he
    l.label (l.scalar.ι v) j = x.board.recorded j (packet x y a q m he v j) :=
  congrArg ((q.collection x y a).key j) (q.offered_read x y a m he hv hj)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Interpret
end
