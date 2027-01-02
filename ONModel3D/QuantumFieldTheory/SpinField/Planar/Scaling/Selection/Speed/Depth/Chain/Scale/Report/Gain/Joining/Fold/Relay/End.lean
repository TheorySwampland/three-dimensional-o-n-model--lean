module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Prefix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! Apply the finite lag estimate at the chosen stopping index, with separate real and signed terminal prices. -/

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
    {B R ε δ D K H E K₀ H₀ E₀ : ℝ}

set_option maxHeartbeats 900000 in
theorem stopped (hi : i ≤ n) (hb : 0 ≤ B) (hr : 0 ≤ R)
    (hε : 0 < ε) (ht : d.r = Arm.test ε d.k j) (hm : m+i ≤ d.m)
    (u : (↥V → A) → (h.panel 0).I) (hu : (h.panel 0).kernel = Kernel.reveal u)
    (hl : Located (h.panel 0).kernel (h.panel 0).region)
    (hs : S.law.Faithful (h.panel 0).kernel d.k d.r δ d.η)
    (hδ : 0 ≤ δ) (hd : δ ≤ 1) (he : d.η ≤ 1)
    (f : (h.panel 0).I → Direction) (hD : 0 ≤ D) (hz : 6*D ≤ d.B^m)
    (hf : ∀ x, testNorm d.k d.r (f x) ≤ D)
    (ho : Rated S d (h.panel i) O d.k K H) (hp : d.Paid K H E)
    (h₀ : Rated S d (h.panel i) O 0 K₀ H₀) (hp₀ : d.Paid K₀ H₀ E₀) :
    ∀ o ≤ d.k, Lag.Terminal S B R O (center S.law (f ∘ u)) i o (d.rate B)
      (exp (ε*j)*(R^3*d.top K (6*D) E*d.rate B^i)) (exp (ε*j)*d.cut K E)
      (d.cut K₀ E₀) 0 := by
  obtain ⟨g,hg,hc⟩ := h.start m u hu hl hs hδ hd he f hD hz hf
  have hw := (h.shorten hi).terminal hb hr hε ht hm hg hc ho hp h₀ hp₀
  have hx := (h.shorten hi).scaled ho hp hb hr hm hg hc
  rw [ht] at hx
  intro o huo
  exact ⟨(extract hε d.k j huo _).trans (mul_le_mul_of_nonneg_left hx (Real.exp_pos _).le),
    fun t ht' b l hl hl' => hw.positive t ht' b l hl (hl'.trans huo),hw.constant⟩

end Route

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay
end
