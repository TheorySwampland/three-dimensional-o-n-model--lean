module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Terminal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Input
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Truncate.Signal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! Preserve a single route along all its prefixes and begin each one at the same revealed centered signal. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay

open Finset PowerSeries WordJet TreeJet
open Network Critical NonGaussian MeasureTheory
open Network.Flow.Mark (Book)
open scoped Classical

variable {A κ : Type} [Fintype A] [Fintype κ]
    {V : Finset Site} {S : System (↥V → A) κ}
    {d : Fee κ} {i j m n : ℕ} {z : ℝ}
    {X O : (↥V → A) → Direction}

attribute [local instance] Panel.finite


open Real (exp)

namespace Route

variable (h : Route S d n)

def shorten (hi : i ≤ n) : Route S d i where
  panel := h.panel
  stage j hj := h.stage j (hj.trans_le hi)
  valid j hj := h.valid j (hj.trans_le hi)

theorem start (m : ℕ) {δ D : ℝ}
    (u : (↥V → A) → (h.panel 0).I) (hu : (h.panel 0).kernel = Kernel.reveal u)
    (hl : Located (h.panel 0).kernel (h.panel 0).region)
    (hs : S.law.Faithful (h.panel 0).kernel d.k d.r δ d.η)
    (hδ : 0 ≤ δ) (hd : δ ≤ 1) (he : d.η ≤ 1)
    (f : (h.panel 0).I → Direction) (hD : 0 ≤ D) (hz : 6*D ≤ d.B^m)
    (hf : ∀ x, testNorm d.k d.r (f x) ≤ D) :
    ∃ g, (h.panel 0).Tracked S d m (center S.law (f ∘ u)) g ∧
      (h.panel 0).charge.mass d.k d.r g ≤ 6*D := by
  rw [hu] at hs
  have ht := Truncate.bounded hs hδ hd he f hD hf
  have hr : center S.law (f ∘ u) = report (h.panel 0).kernel (Truncate.signal S.law u f) := by
    rw [hu,Truncate.centered]
  exact ⟨_,(Panel.initial S d m hl hr (fun i => (ht i).trans hz)).1,
    (h.panel 0).charge.mean_bound ht⟩

end Route

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay
end
