module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Chamber.Solution
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Chamber.Stage
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Layer.Path

/-! The full and stopped paths visit the same physical widths until
the stop. No new terminal operator is inserted at the cutoff. -/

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
open QFTInfra.Foundation (Point)
open Tower
open Registration
open Mark.Orbit (push)
open Mixed (Graph)
open Letter.Period.Magnetic (N)
open Atlas (Cell)

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} {Δ p d u θ : ℝ} {η : Wide}
    [FiniteDimensional ℝ (low Q Δ p)]
    {X : Supply κ Q Δ p d u η}
    {sp : Spectrum Q Δ} {hp : 0 ≤ p}
    {F : Frame κ} {M : Model F} {μ₀ : ℝ}
    {n m b : ℕ} {R K H D c C k e σ : ℝ} {v : Table.Map X.F.Tone}

set_option maxRecDepth 4096
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 180000

local notation "E" => Mass X.F u
local notation "U" => low Q Δ p
local notation "B" => X.F.ratio.val
local notation "Z" => Table.Map X.F.Tone
open Pressure.Grid (canvas)
open Pressure.Grid.Orbit (spatial Step)
open Reference.Intermediate (stop)

variable {a : ℝ} {ha : 0 ≤ a} {k₀ : ℕ} {B₀ p₀ δ R₀ Z₀ H₀ L₀ C₀ : ℝ}
    (s : Atlas.Resolution) (N : ℕ)
    (q : ∀ i : Fin N, Step M (Mass X.F u) (low Q Δ p) (s.width (N-i.succ.val))
      s.b ha k₀ c D B₀ p₀ δ R₀ Z₀ H₀ L₀ C₀)

local notation "raw" => Coupling.spin (F' := X.F) (u := u)
local notation "sign" => Coupling.spin.toContinuousLinearEquiv.toContinuousLinearMap

def take (i : Fin (stop s.k N)) : Fin N :=
  i.castLE (Nat.sub_le N _)

def transition (i : Fin N) :
    Pressure.Grid.Body (s.width (N-i.val)) ha (Carrier.Common E) →L[ℝ]
      Pressure.Grid.Body (s.width (N-i.succ.val)) ha (Carrier.Common E) :=
  transport ha (Tower.Path.consecutive s (le_refl N) i) (q i).derivative

structure Certified (v : Table.Map X.F.Tone) (n : ℕ) (K μ : ℝ) : Prop where
  recorded : ∀ i, Recorded X v n K μ (q i)
  mirror : ∀ i : Fin N, let l := s.width (N-i.succ.val)
    ∀ x, (q i).derivative ((spatial (l*s.b) ha E).isometry x) =
      (spatial l ha E).isometry ((q i).derivative x)
  internal : ∀ i : Fin N, let l := s.width (N-i.succ.val)
    ∀ x, each (canvas l ha) sign ((q i).derivative x) =
      (q i).derivative (each (canvas (l*s.b) ha) sign x)

theorem full_width (hc : c ≤ 4) (i : Fin (N+1)) :
    (Tower.Path.full s N hc).n i = s.width (N-i.val) := rfl

theorem first_width (hc : c ≤ 4) {τ : ℝ} (ht : τ ≤ Real.log 2)
    (i : Fin (stop s.k N+1)) :
    (Tower.Path.first s N hc ht).n i = s.width (N-i.val) := rfl

end Chamber

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
