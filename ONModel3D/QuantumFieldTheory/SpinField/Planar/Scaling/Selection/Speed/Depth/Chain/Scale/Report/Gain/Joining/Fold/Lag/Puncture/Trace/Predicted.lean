module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Trace.Finish.Assemble
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Initial.Result

/-! Predict both insertions on the same physical outer ring at the same displacement and color as the marked word. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Trace

open Critical Filter Reference TreeJet WordJet NonGaussian
open Real (exp)
open Relay.Layout (Placed domain)
open Recovery.Letter
open Recovery.Letter.Restart.Symmetry (Group3)
open Chain.Scale.Report.Gain.Carrier.Balance (crop)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Equator.Window.Ramp.Budget.Plan.Scale (State Growth)
open Survey (Index)
open scoped Classical Topology

variable {A X : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {ν : State} {m g : ℕ} {α H ζ ξ τ : ℝ}
    {K : Channel (width m) (A × Tag.Bits)} {U : ℤ → Expansion ℕ (A × Tag.Bits) X}
    {β : Group3 →* Equiv.Perm (A × Tag.Bits)} {l : Filter ℕ} {T T' : ℕ → ℕ}
    {q : ℕ → ℤ → Letters (A × Tag.Bits)} {ψ : RealTest} {e : Tag.Gain}

local notation "mark" => fun i (z : A × Tag.Bits) => ζ * Tag.mark i z

set_option maxHeartbeats 3400000
set_option maxRecDepth 6000

variable {V : ∀ (_ : ℕ) (j : ℕ), X → X → Word (A × Tag.Bits) (j^2) → Direction}

theorem predicted (hν : IsFreeBoundaryState betaChi ν) (hf : Magnet.Correct ν ψ e ξ τ)
    (hζ : 0 < ζ) (hm : 1 < width m) (hc : Meet.Mixing.Interior K)
    (h : Exchange.Inputs l T K β q U) (hmark : Expense.Marked β mark)
    (hh : ∀ᶠ s in l, T' s ≤ T s)
    (hV : ∀ k : ℕ, ∀ᶠ a in late l T, ∀ x, ‖x‖ ≤ 1 → ∀ y, ‖y‖ ≤ 1 →
      Axial.Fixed β k (V a.1 a.2 x y))
    (hscalar : Relay.Trace.Claim hν ψ e ξ τ hc β q l T' U V) :
    Merge.Predicted l T' K g mark U V h.baseline := by
  obtain ⟨_,_,_,_,hg,_⟩ := id hf
  exact Finish.assembled hν hf hζ hg hm hc h hmark hh hV hscalar
    (Initial.prepared hν hc hmark)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Trace
end
