module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Record.Allowance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Record.Permit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Near.Growth
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Quick.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Band.Price
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! Fix the shared budget for the band and both high-scale estimates before choosing a radius or a child. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Record

open Critical Filter Network MeasureTheory
open Network.Flow.Mark (Book)
open Relay.Clock (Fund Budget OnTime)
open Real (exp log)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open scoped Topology

variable {κ : Type} [Fintype κ] {b : Book κ} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {D₀ A₀ C b₀ M σ G Z β H τ A₂ ψ «λ₀» : ℝ} {B j k l m d : ℕ}
    {a : Fund ν b D₀ A₀ C b₀ B} {t : Budget a.u k l M σ}

def lastCost (a : Fund ν b D₀ A₀ C b₀ B) :=
  let X := a.u.H*(6*D₀)^a.u.l
  Near.factor κ (X+X) (2*Quick.price a.u.l a.u.H D₀)

structure Schedule (a : Fund ν b D₀ A₀ C b₀ B) (t : Budget a.u k l M σ)
    (m d j : ℕ) (G Z β H A₂ ψ «λ₀» : ℝ) : Prop where
  timely : OnTime a t G Z G j
  release : Permit a m j σ H A₂
  precise : 1 ≤ A₂
  bounds : ∀ r : Spacing, r.val ≤ B*(j:ℝ)^d →
    Clock.start (ticket (a := a) t) σ j r ≤ exp (4*σ*j) ∧
      Clock.positive (ticket (a := a) t) σ j ≤ exp (4*σ*j)
  small : Clock.price (ticket (a := a) t) a.c G Z σ β d j ≤ 1
  long : exp (4*σ*j)+exp (4*σ*j) ≤ exp («λ₀»*j)
  near : exp (σ*j)*lastCost a ≤ exp («λ₀»*j)
  band : ∀ n : ℕ, Lag.Band.Debit κ j n k ψ ((B:ℝ)^3*a.a.r)
    (exp (4*σ*j)) (exp (4*σ*j)) 1 1 (Clock.price (ticket (a := a) t) a.c G Z σ β d j) 0

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Record
end
