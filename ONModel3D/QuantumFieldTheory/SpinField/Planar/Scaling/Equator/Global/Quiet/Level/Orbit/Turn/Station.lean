module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Orbit.Turn.Model
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Orbit.Turn.Area
import Mathlib.Tactic.Linarith

/-! A station reads a global patch through a local model. Both
orientations use the same straight chip and the same turn. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Orbit.Turn

open Set Real Metric Biarc Pivot
open Strong.Hinge (arc Paid)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Entropy.PulseWord.Algebra
open scoped RealInnerProductSpace

structure Station (p q : Patch) (f : Frame) (Y : Set Space) (r d s w : ℝ) : Prop where
  anchor : -(3/4:ℝ) ≤ f.base 0
  short : 2*r ≤ 1/10^22
  region : Area q f r
  test : Sight f q.floor q.roof Y r d s w
  chip : 0 < s
  fits : 2*s ≤ r
  same : ∀ y : Space, ‖y‖ = 1 → ‖y-f.base‖ < 2*r →
    (y ∈ q.below ↔ y ∈ p.below) ∧ (y ∈ q.above ↔ y ∈ p.above)
  start : ∀ y : Space, ‖y‖ = 1 → ‖y-f.base‖ < 2*s → q.agrees (Pivot.Support.based f 0) y
  finish : ∀ y : Space, ‖y‖ = 1 → ‖y-f.base‖ < 2*r → r/2 < ⟪f.tangent,y⟫ →
    q.agrees q.floor y

namespace Station

variable {r t d s w l g u C : ℝ} {f : Frame} {p q : Patch} {Y : Set Space}
    (h : Turn.Station p q f Y r d s w)
include h

theorem visible (ht : t ∈ Icc r (2*r)) : Area q f t :=
  ⟨h.region.floor.widen ht.1 (ht.2.trans h.short),
    h.region.roof.widen ht.1 (ht.2.trans h.short),
    h.region.left.widen ht.1 (ht.2.trans h.short),
    h.region.right.widen ht.1 (ht.2.trans h.short)⟩

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {ξ : ℝ → H} {x : H}

local notation "𝓜" => planeNet G.net

theorem direct (m : Seamless 𝓜) (hr : Corner.Rotations G ξ) (v : Vacuum x)
    (hC : 0 ≤ C) (hu : Pivot.Uniform x 𝓜 C)
    (hl : l ∈ Icc (0:ℝ) (1/10^16)) (hd : d ≤ l/4)
    (hg : 0 < g) (hg' : 10000000*g ≤ s) (hp : Paid x 𝓜 (s/2) (4*g) 0 u)
    (ht : t ∈ Icc r (2*r)) : Turn.Pilot x 𝓜 f p.below Y t l s g d u C := by
  have a := h.visible ht
  have k := h.test.widen ht.1
  have h₀ (z : ℂ) (hz : z ∈ ball 0 t) : chart f z ∈ q.below ↔ chart f z ∈ p.below :=
    (h.same _ (chart_unit _ _) ((chart_close f z).trans_lt
      ((mem_ball_zero_iff.mp hz).trans_le ht.2))).1
  have h₁ (z : ℂ) (hz : z ∈ ball 0 (2*s)) :
      chart f z ∈ q.below ↔ z ∈ arc (axis 0) 0 :=
    (h.start _ (chart_unit _ _) ((chart_close f z).trans_lt
      (mem_ball_zero_iff.mp hz))).1.trans (Pivot.Support.based_score f 0 z)
  refine pilot a.direct a.good m hr v hC hu h.anchor (k.observe (by linarith only [ht.2,h.short]))
    hl ⟨h.chip,by linarith only [h.chip,h.fits,ht.1]⟩ hg hg' ?_
    (q.below_open.preimage (chart_continuous f)) ?_ ?_ ?_ ⟨h.test.angle,hd⟩ h.test.away
    (band k a.floor a.roof (fun _ hy => .inl hy.1) (fun _ hy => hy.imp id And.left)) hp
  · exact Set.ext fun z => and_congr_left (h₀ z)
  · exact Set.ext fun z => and_congr_left (h₁ z)
  · exact Set.ext fun z => and_congr_left fun hz =>
      (h₀ z (ball_subset_ball (h.fits.trans ht.1) hz)).symm.trans (h₁ z hz)
  refine ⟨0,?_⟩
  change (chart f ⁻¹' q.below) ∩ _ = (q.floor.curve f).lower ∩ _
  rw [← a.floor.lower]
  ext z
  rw [mem_inter_iff,mem_inter_iff]
  refine and_congr_left fun hz => ?_
  obtain ⟨hn,hf⟩ := side_forward f h.region.floor.scale ht hz
  exact (h.finish _ (chart_unit f z) hn hf).1

theorem inverse (m : Seamless 𝓜) (hr : Corner.Rotations G ξ) (v : Vacuum x)
    (hC : 0 ≤ C) (hu : Pivot.Uniform x 𝓜 C)
    (hl : l ∈ Icc (0:ℝ) (1/10^16)) (hd : d ≤ l/4)
    (hg : 0 < g) (hg' : 10000000*g ≤ s) (hp : Paid x 𝓜 (s/2) (4*g) 0 u)
    (ht : t ∈ Icc r (2*r)) : Turn.Pilot x 𝓜 (opposite f) p.above Y t l s g d u C := by
  have a := h.visible ht
  have k := h.test.reverse.widen ht.1
  have h₀ (z : ℂ) (hz : z ∈ ball 0 t) :
      chart (opposite f) z ∈ q.above ↔ chart (opposite f) z ∈ p.above :=
    (h.same _ (chart_unit _ _) ((chart_close (opposite f) z).trans_lt
      ((mem_ball_zero_iff.mp hz).trans_le ht.2))).2
  have h₁ (z : ℂ) (hz : z ∈ ball 0 (2*s)) :
      chart (opposite f) z ∈ q.above ↔ z ∈ arc (axis 0) 0 := by
    have hh := (h.start _ (chart_unit (opposite f) z) ((chart_close (opposite f) z).trans_lt
      (mem_ball_zero_iff.mp hz))).2
    rw [reverse_based,neg_zero] at hh
    exact hh.trans (Pivot.Support.based_score _ _ _)
  refine pilot a.inverse a.good_inverted m hr v hC hu h.anchor
    (k.observe (by linarith only [ht.2,h.short]))
    hl ⟨h.chip,by linarith only [h.chip,h.fits,ht.1]⟩ hg hg' ?_
    (q.above_open.preimage (chart_continuous _)) ?_ ?_ ?_ ⟨h.test.angle,hd⟩ h.test.reverse.away
    (band k a.floor.opposite a.roof.opposite (fun _ hy => ⟨hy.1,.inl hy.2⟩)
      (fun _ hy => .inl hy.1)) hp
  · exact Set.ext fun z => and_congr_left (h₀ z)
  · exact Set.ext fun z => and_congr_left (h₁ z)
  · exact Set.ext fun z => and_congr_left fun hz =>
      (h₀ z (ball_subset_ball (h.fits.trans ht.1) hz)).symm.trans (h₁ z hz)
  refine ⟨0,?_⟩
  change (chart (opposite f) ⁻¹' q.above) ∩ _ =
    (q.floor.reverse.curve (opposite f)).lower ∩ _
  rw [← a.floor.opposite.lower]
  ext z
  rw [mem_inter_iff,mem_inter_iff]
  refine and_congr_left fun hz => ?_
  obtain ⟨hn,hf⟩ := side_forward (opposite f) h.region.floor.scale ht hz
  rw [opposite_tangent] at hf
  exact (h.finish _ (chart_unit (opposite f) z) hn hf).2

end Station
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Orbit.Turn
end
