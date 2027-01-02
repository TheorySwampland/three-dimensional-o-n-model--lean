module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Middle.Constant
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Middle.Settlement
import Mathlib.Tactic.Positivity

/-! Choose the fourth-moment test price and the absolute cutoff exponent before visiting the enlarged annulus. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era.Middle

open Critical Filter Network MeasureTheory
open Network.Flow.Mark (Book)
open Relay.Clock (Fund Budget)
open Relay.Record (ticket)
open Real (exp)
open scoped Topology

variable {κ : Type} [Fintype κ] {b : Book κ} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {D₀ A₀ C b₀ σ : ℝ} {B j k l d : ℕ}
    {a : Fund ν b D₀ A₀ C b₀ B} {t : Budget a.u k l 2 σ}


variable {M C₀ J : ℕ}

def testPrice (a : Fund ν b D₀ A₀ C b₀ B) (C₀ l : ℕ) :=
  (1+l*Real.log (Clock.base a.u 2))*C₀

def limitPrice (d : Fee κ) := price d 1*(d.a.T*d.u.M)+1

theorem testPrice_nonneg (a : Fund ν b D₀ A₀ C b₀ B) (C₀ l : ℕ) :
    0 ≤ testPrice a C₀ l := by
  have hv := Real.log_nonneg (Clock.base_one a.u 2)
  unfold testPrice
  positivity

theorem testPrice_eq (a : Fund ν b D₀ A₀ C b₀ B) (l : ℕ) (hj : J = C₀*j) :
    exp ((1+l*Real.log (Clock.base a.u 2))*J) = exp (testPrice a C₀ l * j) := by
  rw [testPrice,hj,Nat.cast_mul,mul_assoc]

theorem late_mass (t : Budget a.u k l 2 σ) :
    ∀ᶠ J : ℕ in atTop, limitPrice (ticket (a := a) t) ≤ exp J := by
  simpa only [one_mul] using Clock.large zero_lt_one (limitPrice (ticket (a := a) t))

theorem large_card (κ : Type) [Fintype κ] :
    ∀ᶠ j : ℕ in atTop, 20*(Fintype.card κ:ℝ) ≤ exp j := by
  simpa only [one_mul] using Clock.large zero_lt_one (20*(Fintype.card κ:ℝ))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era.Middle
end
