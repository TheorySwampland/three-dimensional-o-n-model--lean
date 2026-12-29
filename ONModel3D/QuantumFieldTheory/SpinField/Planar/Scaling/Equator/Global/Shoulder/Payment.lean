module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Shoulder.Place
import Mathlib.Tactic.Linarith

/-! Independent vertical sweeps for the two walls. The fixed floor is
restored by a single bottom payment on the enlarged chamber. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Shoulder

open MeasureTheory Set Filter
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Arm Arm.Slot.Step.Jump Rim.Move

variable {S : Finset Sweep.Site → ℝ} {A X : Set ℂ} {f : ℝ → ℝ}
    {l r b b' y s D W L q : ℝ}

theorem bottom (hs : Submodular S) (ht : TranslationInvariant S)
    (hf : Inner.FlipInvariant S) (hd : Allowance S D) (hD : 0 ≤ D)
    (ha : Cut f A) (hh : ∀ u, |f u-y| ≤ 9*L/8) (hx : Sweep.Window X)
    (he : ∀ z ∈ X, l < z.re ∧ z.re < r ∧ |z.im - f z.re| ≤ q*L)
    (hL : 0 < L) (hq : q ∈ Ioc (0:ℝ) (1/64)) (hw : r-l ≤ 6*L)
    (hb : b-y ≤ -(2*L)) (hl : -(5*L) ≤ b-y) (hl' : -(5*L) ≤ b'-y)
    (hs' : 0 < s) (hu : s ≤ L/16) (hw' : 4*s ≤ r-l) :
    gain S X (under l r b A) - gain S X (under l r b' A) ≤ 64*q*(D*(L/s)^2) := by
  have hj (u : ℝ) : f u ≤ y+9*L/8 := by linarith only [(abs_le.mp (hh u)).2]
  have hr (u : ℝ) : (l < l+1*u ∧ l+1*u < r) ↔ 0 < u ∧ u < r-l := by
    simp only [one_mul,lt_add_iff_pos_right,lt_sub_iff_add_lt']
  have h : Track L q (r-l) (seen f l y 1) (place l y 1 ⁻¹' X) := by
    refine ⟨hL,hq.1,hq.2,hw,fun u => hh _,(place_pose l y (.inl rfl)).window hx,?_⟩
    intro z hz
    obtain ⟨hx',hy',hh'⟩ := he (place l y 1 z) hz
    have ht' := (hr z.re).mp ⟨hx',hy'⟩
    refine ⟨ht'.1,ht'.2,?_⟩
    rw [seen,show z.im - (f (l+1*z.re)-y) = (place l y 1 z).im -
      f (place l y 1 z).re by dsimp [place]; ring]
    exact hh'
  rw [gain_place (y := y) ht hf hx ha hj (.inl rfl) hr,
    gain_place (y := y) ht hf hx ha hj (.inl rfl) hr]
  exact h.bottom hs ht hd hD (ha.placed l y 1) hb hl hl' hs' hu hw'

namespace Wall

variable {s ε L q W V D t τ K C α : ℝ} {m : Form}
variable (h : Wall m K τ s L q W V ε f X)
include h

theorem increment (hs : Submodular S) (he : ExteriorMonotone S)
    (ht : TranslationInvariant S) (hf : Inner.FlipInvariant S)
    (hd : Allowance S D) (hD : 0 ≤ D) (hp : TipAt S m K τ C α ε)
    (ha : Cut f A) (hg : ∀ x, |f x| ≤ L) (hw : W+V ≤ 6*L)
    (hu : t ∈ Icc (-(ε/200)) 0) :
    gain S X (under 0 W (-(3*L)) A) - gain S X (under (-V) W (-(3*L)) A) ≤
    C*ε^α + 64*q*(D*(L/s)^2) + (Corridor.cost S W L ε A (f 0) (t+2*q) -
      Corridor.cost S W L ε A (f 0) (t-2*q)) := by
  let E := shift (t*L) X
  let F := shift (t*L) A
  have ht₁ := mul_le_mul_of_nonneg_right hu.1 h.pos.le
  have ht₂ := mul_nonpos_of_nonpos_of_nonneg hu.2 h.pos.le
  have hg' (u : ℝ) : |f u + t*L - 0| ≤ 9*L/8 := by
    obtain ⟨h₁,h₂⟩ := abs_le.mp (hg u)
    exact abs_le.mpr ⟨by linarith only [h₁,ht₁,h.small_step,h.pos],
      by linarith only [h₂,ht₂,h.pos]⟩
  have hv : 0 < V := by
    linarith only [h.reach,mul_le_mul_of_nonneg_right h.thin_tip h.pos.le,h.scale]
  have hw' : W-(-V) ≤ 6*L := by linarith only [hw]
  have h₁ := bottom hs ht hf hd hD (ha.shifted (t*L)) hg' (window_shift h.window (t*L))
    (l := -V) (r := W) (fun z hz => by
      obtain ⟨h₁,h₂,h₃⟩ := h.shifted t z hz
      exact ⟨by linarith only [h₁,hv],h₂,h₃⟩)
    h.pos (show q ∈ Ioc (0:ℝ) (1/64) from ⟨h.thick,h.thin⟩) hw'
    (b := -(3*L)) (b' := -(3*L)+t*L)
    (by linarith only [h.pos]) (by linarith only [h.pos])
    (by linarith only [ht₁,h.small_step,h.pos]) h.margin
    (by linarith only [h.short,h.small_step,h.pos]) (by linarith only [h.span,hv])

  have h₂ := h.move hs he hp ha hu
  have h₃ : gain S E (under 0 W (-(3*L)+t*L) F) ≤
      gain S E (swept W (-(3*L)) L A t) := by
    refine gain_anti hs (window_shift h.window _)
      (ha.sweep h.cap ..) ((ha.shifted _).under
        (D := 9*L/8+t*L) (fun x => add_le_add (h.cap x) le_rfl) ..) ?_
    exact fun z hz => ⟨hz.1,hz.2.1,by linarith only [hz.2.2.1,ht₂],hz.2.2.2⟩
  rw [gain_shift_under ht h.window ha h.cap 0 W _ (t*L),
    gain_shift_under ht h.window ha h.cap (-V) W _ (t*L)]
  unfold E F at h₃
  linarith only [h₁,h₂,h₃]

theorem payment (hs : Submodular S) (he : ExteriorMonotone S)
    (ht : TranslationInvariant S) (hf : Inner.FlipInvariant S)
    (hd : Allowance S D) (hD : 0 ≤ D) (hp : TipAt S m K τ C α ε)
    (ha : Cut f A) (hg : ∀ x, |f x| ≤ L) (hw : W+V ≤ 6*L) :
    gain S X (under 0 W (-(3*L)) A) - gain S X (under (-V) W (-(3*L)) A) ≤
    C*ε^α + 64*q*(D*(L/s)^2) + 8*(q/(ε/200))*(D*(L/s)^2) :=
  Average.neg h.thick h.mesh (by positivity) ((h.mono hs ha).monotoneOn _)
    (h.budget hd ha) (fun _ hz => h.increment hs he ht hf hd hD hp ha hg hw
      ⟨neg_le_neg hz.2,neg_nonpos.mpr hz.1⟩)

end Wall

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Shoulder
end
