module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Tower.Station
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Raw.Equivariance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Raw.Read
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Convolution.Support

/-! The registered chart actually carries compatible singleton
states to the parent and preserves the value against every separated exterior. -/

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

variable (m₀ : Patch.Mesh M K n)
    (a : Patch.Outlet M K (X.m.a*X.F.ratio.val^3) (Patch.sizeFee F book θ C M) s n)
    (i : Cell (n*b)) (y : Carrier.Common (Mass X.F u))

local notation "L" => w.link m₀
local notation "P" => lookup X (w.outlet m₀)
local notation "P′" => lookup X a

def space : Finset (Cell n) → Submodule ℝ W :=
  compatible M X.m.a t.δ η (m₀.pitch w.configured.geometry) S P′

def forward : W →L[ℝ] W := point X L w.station v t.δ S P P′ i

include w m₀ in
theorem fine : Patch.Mesh M K (n*b) := m₀.down w.configured.geometry w.steps w.positive

def incoming := w.space (w.fine m₀) (w.outlet m₀)

theorem input (hy : y ∈ w.incoming m₀ {i}) :
    y ∈ compatible M X.m.a t.δ η (Unroll.pitch L 0) S P {i} := by
  rw [pitch_zero]
  exact hy

theorem carry (hy : y ∈ w.incoming m₀ {i}) :
    w.forward m₀ a i y ∈ w.space m₀ a {Cell.parent w.positive i} :=
  Coupling.Raw.point_mem L w.station w.record S P P′ i rfl w.size (w.input m₀ i y hy)

theorem carried (hy : y ∈ w.incoming m₀ {i}) :
    Pressure.Convolution.Carried (Unroll.Tight M n i.center)
      (Carrier.total (w.forward m₀ a i y)) := by
  intro T ht
  have hf := Coupling.Raw.point_focus (t := t) (X := X) (v := v) L w.station S P P′ i rfl
    (w.input m₀ i y hy)
  exact hf T fun g hg => Pressure.Convolution.Carried.raw M _ hg T ht

theorem external {O : Graph} {R T : Table.Map Graph} (hO : Unroll.Remote M n i.center O)
    (h : Unroll.Raw.Reads M t i O R T) (hy : y ∈ w.incoming m₀ {i}) :
    N.eval _ (Carrier.total y) R = N.eval _ (Carrier.total (w.forward m₀ a i y)) T := by
  obtain ⟨_,e,_,_,hc,hr⟩ := w.columns
  exact Coupling.Raw.point_read L w.station w.record S P P′ i rfl w.read w.inverse w.guard
    (coherent sp e hc hr) hO h (w.input m₀ i y hy)

end Coupling.Tower.Measurement

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
