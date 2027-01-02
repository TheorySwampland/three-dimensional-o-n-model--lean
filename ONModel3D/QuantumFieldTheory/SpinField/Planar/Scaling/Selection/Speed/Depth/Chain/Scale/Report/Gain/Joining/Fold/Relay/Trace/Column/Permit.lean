module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Record.Permit

/-! Select the terminal and truncation precisions at any requested error rate before fixing the center or arm length. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Trace.Column

open Filter MeasureTheory Critical Network
open Network.Flow.Mark (Book)
open Relay.Clock (Fund)
open Real (exp log)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Topology

variable {κ : Type} [Fintype κ] {b : Book κ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {D₀ A₀ C b₀ M σ H : ℝ} {B k l m j : ℕ} {a : Fund ν b D₀ A₀ C b₀ B}

open Relay.Record (radiusCost)

def accuracy (m : ℕ) (σ P : ℝ) := Raw.accuracy (radiusCost m) σ P

def request (a : Fund ν b D₀ A₀ C b₀ B) (m : ℕ) (σ H P : ℝ) :=
  Raw.request a.u.l (radiusCost m) σ P H

structure Permit (a : Fund ν b D₀ A₀ C b₀ B) (m j : ℕ) (σ H A₂ P : ℝ) : Prop where
  growth : a.u.H*exp (H*j)^a.u.l ≤ exp ((1+a.u.l*H)*j)
  paid : exp (radiusCost m*j)*(exp (σ*j)*(exp (-accuracy m σ P*j) +
    Raw.allowance a.u.l a.u.H H σ (Layout.precision a.u) A₂ j)) ≤ exp (-P*j)

theorem permits (a : Fund ν b D₀ A₀ C b₀ B) (m : ℕ) (σ H P : ℝ) :
    ∀ᶠ j : ℕ in atTop, Permit a m j σ H (request a m σ H P) P := by
  filter_upwards [Raw.growth a.u.H H a.u.l,Raw.allowance_paid a.u.l a.u.H H (radiusCost m)
    σ P (Layout.precision a.u)] with j hg hp
  exact ⟨hg,hp⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Trace.Column
end
