module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Tower.Recovery

/-! Name the low-coordinate accuracy needed uniformly on every incoming mesh. -/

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

def Accurate (ξ : ℝ) : Prop :=
  ∀ {n : ℕ} (m₀ : Patch.Mesh M K n) (i : Cell (n*b)) (y : Carrier.Common (Mass X.F u)),
    y ∈ w.incoming m₀ {i} →
      ‖X.m.Q y.1.1 - lookup X (w.outlet m₀) {i} (Carrier.total y)‖ ≤ ξ*‖y‖

theorem accurate (X : Supply κ Q Δ p d u η) (sp : Spectrum Q Δ)
    (M : Model F) (K : ℝ) (s : Spacing) (book : Mark.Book κ) (θ : Wide) (C : ℝ)
    {ξ : ℝ} (hξ : 0 < ξ) :
    ∀ᶠ m : ℕ in atTop, ∀ᶠ v in 𝓝 X.base, ∀ {b : ℕ} {o : F.Tables}
      {l : Grade.Gain F o} {A : ℝ} {t : Grade.Raw l book θ C A Δ}
      (w : Measurement X sp M K s t v m b), w.Accurate ξ := by
  filter_upwards [recovery X sp M K s book θ C hξ] with m hm
  filter_upwards [hm] with v hv b o l A t w n m₀ i y hy
  exact hv w m₀ i y hy

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Tower.Measurement
end
