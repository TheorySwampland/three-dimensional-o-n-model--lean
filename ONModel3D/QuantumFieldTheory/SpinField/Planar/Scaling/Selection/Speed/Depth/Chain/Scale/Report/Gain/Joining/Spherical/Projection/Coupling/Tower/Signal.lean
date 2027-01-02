module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Recovery.Read
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Tower.Point

/-! The regular component of a compatible singleton gives exactly the finite history of its picture. The mixed component is read without any truncation error. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Tower.Measurement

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

variable (m₀ : Patch.Mesh M K n)
    (a : Patch.Outlet M K (X.m.a*X.F.ratio.val^3) (Patch.sizeFee F book θ C M) s n)
    (i : Cell (n*b)) (y : Carrier.Common (Mass X.F u))

local notation "L" => w.link m₀
local notation "P" => lookup X (w.outlet m₀)
local notation "P′" => lookup X a

open Network.Flow.Joint.Change (exterior)

theorem readings {e : E} {z : G}
    (hy : Paired M X.m.a t.δ η i (Unroll.pitch L 0) e z) :
    Recovery.read X m v e = (w.link m₀).scan i (w.station i) t.δ z := by
  refine Recovery.equal X L i (w.station i) v e z fun j => ?_
  have ht := Coupling.Raw.input_row L i w.record (w.station i) (w.read i) (Nat.le_of_lt_succ j.isLt) hy
  rw [Unroll.direct,_root_.smul_apply,map_smul,Unroll.sampled_apply] at ht
  have hp : 0 < τ₀ := w.price.pos
  exact smul_right_injective (κ → ℝ) (pow_pos (inv_pos.mpr hp) (j.val+1)).ne' ht

theorem retained (hy : y ∈ w.incoming m₀ {i}) :
    Recovery.retained X m v (toFace S P i y).1.1 = P {i} y.1.2 := by
  have hz := linked S P (w.input m₀ i y hy)
  rw [Recovery.retained,ContinuousLinearMap.comp_apply,
    w.readings m₀ (Orientation.choose i) hz.1,lookup_single]
  rfl

theorem difference (hy : y ∈ w.incoming m₀ {i}) :
    X.m.Q y.1.1 - P {i} (Carrier.total y) =
      (X.m.Q - Recovery.retained X m v) (toFace S P i y).1.1 := by
  rw [_root_.sub_apply,w.retained m₀ i y hy]
  change X.m.Q y.1.1 - P {i} (y.1.2 + y.2) =
    X.m.Q (y.1.1 + -(S (P {i} y.2))) - P {i} y.1.2
  rw [map_add,map_add,map_neg,w.right]
  abel

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Tower.Measurement
end
