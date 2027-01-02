module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Clock.Limit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! Fix the prices before choosing the initial radius and stopping index. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Record

open Filter MeasureTheory Critical Network
open Network.Flow.Mark (Book)
open Relay.Clock (Budget Fund)
open Real (exp)
open scoped Topology

variable {κ : Type} [Fintype κ] {b : Book κ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {D₀ A₀ C b₀ M σ : ℝ} {B k l : ℕ} {a : Fund ν b D₀ A₀ C b₀ B}

def ticket (t : Budget a.u k l M σ) := t.fee 1 1 le_rfl

theorem allowance (t : Budget a.u k l M σ) (hσ : 0 < σ) (d : ℕ) :
    ∀ᶠ j : ℕ in atTop, ∀ r : Spacing, r.val ≤ B*(j:ℝ)^d →
      Clock.start (ticket (a := a) t) σ j r ≤ exp (4*σ*j) ∧
      Clock.positive (ticket (a := a) t) σ j ≤ exp (4*σ*j) := by
  let T := ticket (a := a) t
  filter_upwards [Clock.first_bound hσ T B d,Clock.positive_bound hσ T] with j hj hp r hr
  exact ⟨hj r hr,hp⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Record
end
