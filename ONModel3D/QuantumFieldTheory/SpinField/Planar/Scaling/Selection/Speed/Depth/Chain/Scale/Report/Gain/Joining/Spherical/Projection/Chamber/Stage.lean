module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Tracks
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Center
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Orbit.Step

/-! Identify the graph and regular fibers of a pressure step with
those of the actual singleton charts and frozen vacuum functional. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

namespace Chamber

open Filter
open scoped Topology Classical
open Network Network.Flow
open Calibration.High (Supply)
open Network.Eliminate (low)
open Network.Flow.Slot (Mass dimension)
open Registration
open Mixed (Graph)
open Letter.Period.Magnetic (N)
open Atlas (Cell)
open Pressure.Grid (canvas)
open Pressure.Grid.Orbit (Step)

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} {Δ p d u : ℝ} {η : Wide} [FiniteDimensional ℝ (low Q Δ p)]
    {X : Supply κ Q Δ p d u η} {F : Frame κ} {M : Model F} {n m b l k₀ : ℕ}
    {a c D B₀ p₀ δ R Z₀ H₀ L₀ C₀ μ K : ℝ} {ha : 0 ≤ a}
    (s : Step M (Mass X.F u) (low Q Δ p) l b ha k₀ c D B₀ p₀ δ R Z₀ H₀ L₀ C₀)
    {v : Table.Map X.F.Tone}

set_option maxRecDepth 4096
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 180000

local notation "E" => Mass X.F u
local notation "U" => low Q Δ p
local notation "G" => N Graph
local notation "L" => Carrier.Common E

structure Recorded (X : Supply κ Q Δ p d u η) (v : Table.Map X.F.Tone) (n : ℕ) (K μ : ℝ)
    (s : Step M (Mass X.F u) (low Q Δ p) l b ha k₀ c D B₀ p₀ δ R Z₀ H₀ L₀ C₀) : Prop where
  read : ∀ i : Cell (l*b), s.m.read {i} = Coupling.read X
  vacuum : s.m.empty = Coupling.empty M X.F u η (l*b)
  law : ∀ i, Measured.Law X G n v K (Orientation.offset μ (Cell.parent s.w.positive i) i)
    (s.w.point i)
  blind : ∀ i, Carrier.Blind (s.w.point i)

variable {t : Critical.Spacing} {H : ℝ}
    (h : Patch.Link M μ (X.m.a*X.F.ratio.val^3) t l b m)
    (q : ∀ x : Cell (l*b), Patch.Station M Cell.center x H)
    (z : Patch.Outlet M μ (X.m.a*X.F.ratio.val^3) H t l)
    (S : low Q Δ p →L[ℝ] Mass X.F u) {δ₀ : ℝ} (hδ : 0 ≤ δ₀) (hd : δ₀ ≤ 2)

theorem recorded (hS : ∀ y, X.m.Q (S y) = y) (hH : 0 ≤ H)
    (hp : Patch.Prepared X M μ H t m v K) (hv : dimension X.o η v = δ₀)
    (hr : ∀ i : Cell (l*b), s.m.read {i} = Coupling.read X)
    (he : s.m.empty = Coupling.empty M X.F u η (l*b))
    (ht : ∀ i, s.w.point i = Coupling.point X h q v δ₀ S
      (Coupling.lookup X (h.outlet q hδ hd)) (Coupling.lookup X z) i) :
    Recorded X v (m+1)
      (Coupling.toll X S M μ (X.m.a*X.F.ratio.val^3) H t ^ 2 * K) μ s := by
  refine ⟨hr,he,fun i => ?_,fun i => ?_⟩
  · rw [ht]
    exact Coupling.tracks X S h q z v hδ hd i hS hH hp hv
  rw [ht]
  exact Coupling.blind X S h q z v hδ hd i

theorem Recorded.point (r : Recorded X v n K μ s) (i : Cell (l*b)) (z : L) :
    s.derivative ((canvas (l*b) ha).inject ℝ (fun _ => L) {i} z) =
      (canvas l ha).inject ℝ (fun _ => L) {Cell.parent s.w.positive i}
        (s.w.point i (Coupling.subtractVacuum X M (l*b) z)) := by
  refine (s.point i z).trans ?_
  rw [r.read,r.vacuum]
  rfl

end Chamber

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
