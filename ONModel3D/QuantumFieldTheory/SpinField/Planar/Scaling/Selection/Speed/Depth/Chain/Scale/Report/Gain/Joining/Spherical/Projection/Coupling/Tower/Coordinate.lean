module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Tower.Point
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Tower.Path
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Price

/-! All chart symmetries and the stage price hold simultaneously
for the measured singleton transition. -/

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

theorem mirror (ha : Natural S P′) :
    w.forward m₀ a i.mirror (Reflected.change Reflected.action y) =
      Reflected.change Reflected.action (w.forward m₀ a i y) :=
  point_mirror L w.station i (w.natural m₀) ha y t.δ

theorem internal (ha : Natural S P′) :
    w.forward m₀ a i (spin y) = spin (w.forward m₀ a i y) := by
  obtain ⟨_,e,_,_,hc,hr⟩ := w.columns
  exact Coupling.Raw.point_spin L w.station w.record sp e hc hr (Grade.Raw.law_similar t.exchangeable t.conformal)
    (invariant sp e hc hr) w.sign w.inverse w.read i (w.natural m₀) ha y

theorem at_mirror (x : Cell n) (z : G) :
    P′ {x.mirror} (Reflected.reflect z) = P′ {x} z := by
  simpa only [Finset.image_singleton] using lookup_mirror X a {x} z

theorem at_many {T : Finset (Cell n)} (ht : ∀ i, T ≠ {i}) : P′ T = 0 := by
  have hx : ¬∃ i, T = {i} := by rintro ⟨i,hi⟩; exact ht i hi
  rw [lookup,dite_eq_right hx]

theorem unit {C₀ D A₀ B : ℝ}
    (hD : Coupling.price X S M K H s C₀ ≤ D) (hA : 0 ≤ A₀) (hB : 1 ≤ B)
    (hd : 0 ≤ d) (hp : Patch.Prepared X M K H s m v C₀) :
    ‖w.forward m₀ a i‖ ≤ D * (B * Real.exp (M.toll A₀) * 2) :=
  price_unit X S hD hA hB L w.station a w.small.1 w.small.2 w.right
    (abs_nonneg _) hd hp w.height i

end Coupling.Tower.Measurement

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
