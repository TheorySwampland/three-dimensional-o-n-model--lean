module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Raw.Growth
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Clock.Time
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! Choose a single exponential precision for replacing both layers before the last stopping time. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Record

open Filter MeasureTheory Critical Network
open Network.Flow.Mark (Book)
open Relay.Clock (Fund)
open Real (exp log)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Topology

variable {κ : Type} [Fintype κ] {b : Book κ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {D₀ A₀ C b₀ M σ H : ℝ} {B k l m j : ℕ} {a : Fund ν b D₀ A₀ C b₀ B}

def radiusCost (m : ℕ) := 3*log (width m)
def accuracy (m : ℕ) (σ : ℝ) := Raw.accuracy (radiusCost m) σ 1

def request (a : Fund ν b D₀ A₀ C b₀ B) (m : ℕ) (σ H : ℝ) :=
  Raw.request a.u.l (radiusCost m) σ 1 H

structure Permit (a : Fund ν b D₀ A₀ C b₀ B) (m j : ℕ) (σ H A₂ : ℝ) : Prop where
  growth : a.u.H*exp (H*j)^a.u.l ≤ exp ((1+a.u.l*H)*j)
  paid : exp (radiusCost m*j)*(exp (σ*j)*(exp (-accuracy m σ*j) +
    Raw.allowance a.u.l a.u.H H σ (Layout.precision a.u) A₂ j)) ≤ exp (-1*j)
  small : exp (-1*j) ≤ 1/2

theorem permits (a : Fund ν b D₀ A₀ C b₀ B) (m : ℕ) (σ H : ℝ) :
    ∀ᶠ j : ℕ in atTop, Permit a m j σ H (request a m σ H) := by
  filter_upwards [Raw.growth a.u.H H a.u.l,Raw.allowance_paid a.u.l a.u.H H (radiusCost m)
    σ 1 (Layout.precision a.u),(Clock.tiny (show (0:ℝ) < 1 from zero_lt_one)).eventually_lt_const
      (show (0:ℝ) < 1/2 by norm_num)]
    with j hg hp hs
  exact ⟨hg,hp,hs.le⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Record
end
