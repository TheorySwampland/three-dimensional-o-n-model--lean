module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Shoulder.Gauge
import Mathlib.Tactic.Linarith

/-! Put both walls and floors in the same two horizontal coordinates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Shoulder

open MeasureTheory Set Filter
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Arm Arm.Slot.Step.Jump Rim.Move

variable {S : Finset Sweep.Site → ℝ} {A X : Set ℂ} {f : ℝ → ℝ}
    {m : Form} {K τ w L q ε s C D α : ℝ} {c : ℂ}

def chamber (S : Finset Sweep.Site → ℝ) (c : ℂ) (X A : Set ℂ) (l r d : ℝ) :=
  gain S X (under (c.re+l) (c.re+r) (c.im-d) A)

namespace Gauge

variable (h : Gauge m K τ w L q ε c f X)
include h

theorem cap' (u : ℝ) : f u ≤ c.im+L := by
  linarith only [(abs_le.mp (h.cap u)).2]

theorem chamber_eq (ha : Cut f A) (S : Finset Sweep.Site → ℝ) (r : ℝ) {d : ℝ} (hd : L < d) :
    gain S X (box c r d ∩ A) = chamber S c X A (-r) r d := by
  have he : box c r d ∩ A = under (c.re+ -r) (c.re+r) (c.im-d) A := by
    ext z
    constructor
    · rintro ⟨⟨hx,hy⟩,hz⟩
      obtain ⟨h₁,h₂⟩ := abs_lt.mp hx
      exact ⟨by linarith only [h₁],by linarith only [h₂],
        by linarith only [(abs_lt.mp hy).1],hz⟩
    rintro ⟨h₁,h₂,h₃,h₄⟩
    refine ⟨⟨abs_lt.mpr ⟨by linarith only [h₁],by linarith only [h₂]⟩,
      abs_lt.mpr ⟨by linarith only [h₃],?_⟩⟩,h₄⟩
    linarith only [ha.above z h₄,h.cap' z.re,hd]
  rw [chamber,he]

theorem floor (hs : Submodular S) (ht : TranslationInvariant S)
    (hf : Inner.FlipInvariant S) (hd : Allowance S D) (hD : 0 ≤ D)
    (ha : Cut f A) {r b b' : ℝ} (hr : w ≤ r) (hr' : r ≤ 2*w)
    (hb : 2*L ≤ b) (hu : b ≤ 5*L) (hl : b' ≤ 5*L) :
    chamber S c X A (-r) r b - chamber S c X A (-r) r b' ≤
      64*q*(D*(L/(inset K τ*ε*L))^2) := by
  have hp := h.test.window
  have hv := mul_le_mul_of_nonneg_right h.ratio.2 h.pos.le
  unfold chamber
  refine bottom hs ht hf hd hD ha (y := c.im) (fun u => (h.cap u).trans
    (by linarith only [h.pos])) hp ?_ h.pos h.thick
    (by linarith only [hr',h.frame.length,h.pos]) (by linarith only [hb])
    (by linarith only [hu]) (by linarith only [hl]) h.margin
    (by linarith only [h.length,hv,h.pos]) (by linarith only [h.length,hr,h.frame.width,h.gap])
  intro z hz
  obtain ⟨ha',hb'⟩ := h.test.thin z hz
  exact ⟨by linarith only [(abs_le.mp ha').1,hr,h.gap],
    by linarith only [(abs_le.mp ha').2,hr,h.gap],hb'⟩

theorem flank (hs : Submodular S) (he : ExteriorMonotone S) (ht : TranslationInvariant S)
    (hf : Inner.FlipInvariant S) (hd : Allowance S D) (hD : 0 ≤ D)
    (hp : TipAt S m K τ C α ε) (ha : Cut f A)
    {l r a b x j W : ℝ} (hj : j = 1 ∨ j = -1)
    (hr : ∀ u : ℝ, c.re+l < x+j*u ∧ x+j*u < c.re+r ↔ 0 < u ∧ u < W)
    (hw : ∀ u : ℝ, c.re+a < x+j*u ∧ x+j*u < c.re+b ↔ -w < u ∧ u < W)
    (hw' : W+w ≤ 6*L)
    (hz : Wall m K τ s L q W w ε (seen f x c.im j) (place x c.im j ⁻¹' X)) :
    chamber S c X A l r (3*L) - chamber S c X A a b (3*L) ≤
      C*ε^α + 64*q*(D*(L/s)^2) + 8*(q/(ε/200))*(D*(L/s)^2) := by
  unfold chamber
  rw [gain_place (y := c.im) ht hf h.test.window ha h.cap' hj hr,
    gain_place (y := c.im) ht hf h.test.window ha h.cap' hj hw,
    show c.im-3*L-c.im = -(3*L) by ring]
  exact hz.payment hs he ht hf hd hD hp (ha.placed ..) (fun _ => h.cap _) hw'

end Gauge

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Shoulder
end
