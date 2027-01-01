module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Pass

/-! Combine absolute and projected prices for the very same predicted report. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay

open Finset PowerSeries WordJet TreeJet
open Network Critical NonGaussian MeasureTheory
open Network.Flow.Mark (Book)
open scoped Classical

variable {A κ : Type} [Fintype A] [Fintype κ]
    {V : Finset Site} {S : System (↥V → A) κ}
    {d : Fee κ} {i j m n : ℕ} {z : ℝ}
    {X O : (↥V → A) → Direction}

attribute [local instance] Panel.finite

variable {P T : Panel (↥V → A)} {f : P.I → Direction}

namespace Pass

variable (h : Pass S d j P T) (hn : n ≤ d.m) (hf : P.Tracked S d n X f)

include h hn hf

theorem first (hz : P.charge.mass d.k d.r f ≤ z) :
    T.cost d (h.output (X := X) f) ≤ d.a.r*(d.a.T*z) + (1+d.u.L)*d.ξ := by
  have he := Mark.first h.measured d.u.tuning d.small (h.linked hf) d.u.reserve
    h.domination d.u.block hz (d.errors.first n hn)
  exact d.u.reserve.rate.first ((P.charge.mass_pos ..).trans hz) he.1 he.2

theorem later (hc : h.Contracts) :
    T.cost d (h.output (X := X) f) ≤ d.a.r*P.cost d f + (1+d.u.L)*d.ξ := by
  have he := Mark.later h.measured d.u.tuning d.small (h.linked hf) d.u.reserve
    h.domination d.u.ceiling d.u.price hc d.defect_nonneg (d.errors.later n hn)
  exact d.u.reserve.rate.advance (P.score d f).abs_nonneg (P.score d f).point_nonneg he.1 he.2

end Pass

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay
end
