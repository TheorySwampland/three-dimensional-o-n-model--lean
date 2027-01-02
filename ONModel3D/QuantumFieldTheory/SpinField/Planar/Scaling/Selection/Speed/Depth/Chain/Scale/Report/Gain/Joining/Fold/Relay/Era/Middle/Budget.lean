module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Middle.Payment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Record.Allowance

/-! Pay for both terminal degrees with an exterior allowance up to the full exponential price of the dilated panel. -/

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

structure Funded (d₀ : Fee κ) (d B j : ℕ) (σ : ℝ) : Prop where
  first_le : ∀ r : Spacing, r.val ≤ B*(j:ℝ)^d →
      ∀ H ≥ 1, first d₀ H σ j r ≤ H*exp (4*σ*j)
  later_le : ∀ H ≥ 1, later d₀ H σ j ≤ H*exp (4*σ*j)
  price_le : ∀ H ≤ exp j, price d₀ H ≤ exp (2*j)

theorem funded (t : Budget a.u k l 2 σ) (hσ : 0 < σ) (d : ℕ) :
    ∀ᶠ j in atTop, Funded (ticket (a := a) t) d B j σ := by
  let T := ticket (a := a) t
  filter_upwards [initial hσ T B d,subsequent hσ T,payable T] with j hi hl hp
  exact ⟨hi,hl,hp⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era.Middle
end
