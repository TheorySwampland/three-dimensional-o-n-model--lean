module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Window.Combine
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Drive.Source
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Feedback.Running.Comparison
import Mathlib.Tactic.Linarith

/-! The full translated thin ring window, with the first side allowed to be stationary. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect

namespace Window

open Filter MeasureTheory Reference Carrier Readout Stage
open Recovery.Letter (Word)
open Recovery.Letter.Restart.Symmetry (Group3)
open Recovery.Layer.Band.Tree (extent)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Real (log sqrt)
open Shape (Physics Request Stock)
open Reflect.Source (Meter Known Evidence History Archive Claim)
open Meet (PositiveScale)
open scoped Topology Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {a b m h r₀ B J k n i : ℕ} {K : Channel (width h) A} {hk : Meet.Mixing.Interior K}
    {L σ C D E c η κ α y u ε U V W : ℝ} {j : ℤ} {β : Group3 →* Equiv.Perm A}
    {l : Filter ℕ} {w : ℕ → ℝ} {x : Test w L} {P : Physics} {s : Request P B y u ε}
    {p q : ℕ → ℤ → Letters A} {f g : ℕ → ℤ → ∀ r, Word A r → ℝ}
    {r : Tier.Route A (Word A h)} {e : A ≃ A}

variable (X : Lane P β hk l w m p f) (Y : Lane P β hk l w m q g)

include X Y in
theorem thin_window (hw : PositiveScale l w) (hh : 1 ≤ h) (h₀ : ∀ y a, P.κ ≤ (K.rule y).mass a)
    (hA : Archive P.ν r η κ α D) (hX : Opening.Access P.ν r η κ α D e l w m p q)
    (hs : Feedback.NearBound l w m p q (Spin.Drive.family β f) (Spin.Drive.family β g)) :
    ThinWindow l w m p q := by
  obtain ⟨σ,hσ,c,hc,b,hs⟩ := hs
  refine ⟨σ,hσ,P.gain,P.pos,?_⟩
  intro y u ε hy hy' hu hu' hε B hB U _ a ha
  obtain ⟨s,hg⟩ := Shape.request P hB hy' hu (by linarith only [hu',hy]) hε
    (Source.local_poly X.t Y.t)
  have hsum : Sums β l w m p q f g a b c σ := by
    intro W hW
    obtain ⟨C,hC,h⟩ := hs W hW a ha
    exact ⟨C,hC,h⟩
  exact combine X Y s hw hσ hc hh h₀ hA hX hsum hg U

end Window

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect
end
