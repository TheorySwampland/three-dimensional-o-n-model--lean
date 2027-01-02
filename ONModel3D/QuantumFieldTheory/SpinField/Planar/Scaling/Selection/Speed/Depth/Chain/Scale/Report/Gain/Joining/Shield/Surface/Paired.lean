module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Surface.Funding
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Quote.Paired

/-! The weak quoted frame and the strong measured frame use the same spacing, mark multiplier, and orthonormal templates. No equality of their tables is used. -/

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

theorem same_period : B.X.F.period = a.t.frame.period :=
  B.J.period.trans (B.t.period.trans a.t.period.symm)

theorem same_length : B.X.F.long = a.t.frame.long :=
  B.J.long.trans (B.t.long.trans a.t.long.symm)

theorem same_price : B.X.m.a = a.t.gain.a := B.J.price.trans a.gain

theorem paired (p : Demand sp) (hc : C₀ = (a.bid (Seed.Cap.Occupied.Quote.issue sp p)).cost) (hL : 4096 ≤ L) :
    ∃ m : Model a.t.frame, m.cost ≤ B.X.F.cost ∧
      Seed.Cap.Occupied.Quote.Ready a.t.gain a.t.book Q Δ (p a.t B.d B.u U)
        (innerProtection L w) (a.bid (Seed.Cap.Occupied.Quote.issue sp p)).width m ∧
      64*m.guard*a.t.frame.period = U ∧
      m.loss ≤ entryWidth.val ∧
      ∀ X : Finset Site, ∀ r₀ u : ℝ, u ≤ 1 → ∀ᶠ j : ℕ in atTop,
        ∃ n : ℕ, 0 < n ∧ m.radius*(1/(n:ℝ)) ≤ 1 ∧
          Budget m B.X.F n (Slot.scale a.t.frame j) entryWidth terminalWidth B.X.m.a ∧
          ∀ V ⊆ X, Room m B.X.F u r₀ V n (Slot.scale a.t.frame j) := by
  obtain ⟨m,hm,h,hg⟩ := Seed.Cap.Occupied.Quote.paired a p hc hL
  refine ⟨m,hm,h,hg,h.loss_small,fun X r₀ u hu => ?_⟩
  rw [same_price a]
  exact (funded h (same_period a) (same_length a) (hg.trans B.protect.symm).le hm X r₀ hu).2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Chart
end
