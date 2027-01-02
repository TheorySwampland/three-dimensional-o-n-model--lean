module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Middle.Bridge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Middle.Settlement
import Mathlib.Tactic.Positivity

/-! Change the exterior before expanding the packet of interior templates. Both vacuum and joint terms use the same test estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era.Middle

open Finset PowerSeries WordJet TreeJet
open Network Critical NonGaussian MeasureTheory
open Network.Flow.Mark (Book)
open scoped Classical

variable {A κ : Type} [Fintype A] [Fintype κ]
    {V : Finset Site} {S : System (↥V → A) κ}
    {d : Fee κ} {i j m n : ℕ} {z : ℝ}
    {X O : (↥V → A) → Direction}

attribute [local instance] Panel.finite


open Real (exp log)
open Actual.Ancestor (BoundedJet)
open Chain.Scale.Report.Gain.Carrier.Balance (Moment)
variable {k : ℕ} {σ H E K : ℝ}



variable {O₀ : (↥V → A) → Direction} {U : Set Site} {B : ℝ} {J M M₀ C l : ℕ}

theorem replace (h : Route S d n) (hσ : 0 < σ) (hs : σ ≤ 1)
    (hr : d.r = Arm.test σ d.k J) (hl : d.m = l*J)
    (ho : Rated S d (h.panel n) 1 d.k K 1)
    (hp : d.Paid K 1 (exp (-σ*J))) (hb : K*(d.a.T*d.u.M)+1 ≤ exp J)
    (hn : n ≤ d.m) (hn' : n ≤ J) (hi : i+1 ≤ n)
    (hz : (h.panel n).region ⊆ U) (hH : 1 ≤ H)
    (ht : exp ((1+l*log d.B)*J) ≤ H)
    (hB : 1 ≤ B) (hc : 20*(Fintype.card κ:ℝ) ≤ exp j) (hJ : J = C*j)
    (hM : request C M B ≤ M₀)
    (he : Agrees S.law d.k U H (exp (-(M₀:ℝ)*j)+exp (-(M₀:ℝ)*j)) O O₀)
    (b : κ) {q : ℕ} (hq : q ≤ d.k) :
    |arm S B (remove S.law O) n i b q - arm S B (remove S.law O₀) n i b q| ≤ exp (-(M:ℝ)*j) := by
  refine le_trans ?_ (settle κ hc hJ hB (hi.trans hn') hs hM)
  exact term h hσ hr (zero_le_one.trans hB) hi (by positivity)
    (fun a => transfer h hσ hs hr hl ho hp hb hn (by omega) a hz hH ht he) b hq

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era.Middle
end
