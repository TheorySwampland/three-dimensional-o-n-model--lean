module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Surface.Paired
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Splice.Radius
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! The powers in the genuine orthogonal display leave every protected leg with radius at most a quarter of the initial spacing. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Chart

open Network Network.Flow
open Network.Eliminate (low Label)
open Letter.Packet.Field.Annulus.Symmetry (fixedEigen sector)
open Calibration.Parent.Seed.Orbit (Display Bid)
open Critical MeasureTheory NonGaussian
open Spherical.Projection.Registration (Model)
open scoped Classical

set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 2200000
set_option maxRecDepth 6144

variable {Q : FieldLaw 2} {Δ : ℝ} {sp : Spectrum Q Δ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {hν : IsFreeBoundaryState betaChi ν} {p₀ : RealTest}
    {w r M : ℕ} {L U C₀ : ℝ}
    {y : OrthonormalBasis (Fin r) ℝ (fixedEigen sp.system sp.orthogonal 3)}


open Calibration.Parent.Seed.Orbit (innerProtection outerProtection inner_le protection_le outer_bound)

variable {B : Calibration.Parent.Seed.Orbit.Display hν S p₀ sp y M w U U C₀}
    (a : Calibration.Parent.Seed.Orbit.Pairing B L)
open Filter
open Seed.Cap.Occupied.Quote (Ready Demand issue)
include a

theorem exact_guard : B.X.F.protect = (32768*L)*B.X.F.period^3 := by
  rw [B.protect.trans a.outer,B.ternary,outerProtection,Calibration.Parent.Seed.Orbit.protection]
  ring

theorem separated (hL : 4096 ≤ L) (hβ : 131072*L ≤ ((3^w:ℕ):ℝ))
    {u r₀ : ℝ} (hu : u ≤ r₀) (hr : ∃ k : ℤ, r₀ = B.X.F.period^k)
    {X : Finset Site} {v : Flow.Family} (hv : Acceleration.Support.Carrier B.X.F u r₀ X v) :
    Trace.Component.Splice.Short B.X.F r₀ v := by
  exact Trace.Component.Splice.short (exact_guard a) (by linarith only [hL])
    (by rw [B.ternary]; linarith only [hβ]) hr hu hv

theorem separated_at (hL : 4096 ≤ L) (hβ : 131072*L ≤ ((3^w:ℕ):ℝ))
    (j : ℕ) {u : ℝ} (hu : u ≤ (Slot.scale B.X.F j).val)
    {X : Finset Site} {v : Flow.Family}
    (hv : Acceleration.Support.Carrier B.X.F u (Slot.scale B.X.F j).val X v) :
    Trace.Component.Splice.Short B.X.F (Slot.scale B.X.F j).val v :=
  separated a hL hβ hu ⟨_,Slot.scale_lattice B.X.F j⟩ hv

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Chart
end
