module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Middle.Mass
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Middle.Pair

/-! Estimate the full centered transfer on the polynomial window with the same measured constant exterior at every cut. -/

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



variable {O₀ : (↥V → A) → Direction} {U : Set Site}

theorem transfer (h : Route S d n) (hσ : 0 < σ) (hs : σ ≤ 1)
    (hr : d.r = Arm.test σ d.k j) (hl : d.m = m*j)
    (ho : Rated S d (h.panel n) 1 d.k K 1)
    (hp : d.Paid K 1 (exp (-σ*j))) (hb : K*(d.a.T*d.u.M)+1 ≤ exp j)
    (hn : n ≤ d.m) (hi : i < n) (a : κ)
    (hz : (h.panel n).region ⊆ U) (hH : 1 ≤ H)
    (ht : exp ((1+m*log d.B)*j) ≤ H)
    (he : Agrees S.law d.k U H E O O₀) :
    testNorm d.k 1 (S.arm (remove S.law O) i n a -
      S.arm (remove S.law O₀) i n a) ≤ E+E*exp (2*j) := by
  have hg := (guarded h hσ hr hn hi a).mono hz ((guard_le hs hl).trans ht)
  have h₀ : exp (-σ*j) ≤ 1 := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hσ.le) (Nat.cast_nonneg _))
  have hu := (mass h hσ hr ho hp hn hi a).trans (mass_le hs hb h₀)
  exact he.centered hH hg hu

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era.Middle
end
