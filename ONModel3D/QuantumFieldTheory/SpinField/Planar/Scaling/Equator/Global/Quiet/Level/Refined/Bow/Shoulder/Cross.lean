module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Shoulder.Diameter
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Contact.Rims
import Mathlib.Tactic.Linarith

/-! In the direct comparison the two caps are exact at
both endpoints. For the short comparison each endpoint lies on
the middle circle and on one of its two neighbours. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Shoulder

open Real Set Metric
open Latitude (widths)
open Bow.Fan (Chart pairChart Sweep notch Crossing)
open Bow.Contact (Panel Parts)

variable {θ d b u t v β w l : ℝ} {X Y : ℝ → Set ℂ} {p : ℝ → ℂ} {k : ℝ → ℝ}

theorem pair (h : Panel θ d u β w l) (hu : u ≤ π/2) (b : ℝ) :
    Parts θ w l (pairChart θ d b u)
      (fun r => cap (θ,r) d (b+u)) (fun r => cap (θ,r) d (b-u)) := by
  have hs := h.scene.pair_disks (le_refl 50000) b
  obtain ⟨h₁,h₂⟩ := front_pin (c := u) (b := b) h hs (abs_of_pos h.scene.angle.1).le
  obtain ⟨h₃,h₄⟩ := back_pin (a := u) (b := b) h hs (abs_of_pos h.scene.angle.1).le
  exact parts (fun _ => h.pair_rim hu b) (h₁.four h₂ (fun _ _ _ _ => ⟨Iff.rfl,Iff.rfl⟩))
    (h₃.four h₄ (fun _ _ _ _ => ⟨Iff.rfl,Iff.rfl⟩))

theorem notch_pin (h : Panel θ d (2*t) β w l)
    (hs : Sweep 50000 β X Y (notch θ d b t k))
    (ht : p = (notch θ d b t k).start ∨ p = (notch θ d b t k).finish)
    (hv : v ∈ Fan.band b (2*t)) (he : ∀ r ∈ widths, Fan.score θ d r (p r) v = 0) :
    Pin θ d (2*t) β w l (notch θ d b t k) X Y p v := by
  refine ⟨h,hs,?_,ht,he,?_⟩
  · intro r hr
    have ha := h.scene.view hr
    dsimp only [notch]
    rw [ha.norm]
    exact ⟨by linarith only [ha.offset_bounds.2],by linarith only [ha.range.2]⟩
  intro r hr
  have hh := h.scene.view hr
  have ha : |v-b| ≤ 2*t :=
    abs_le.mpr ⟨by linarith only [hv.1],by linarith only [hv.2]⟩
  refine (Fan.post_dist hh v b).trans ?_
  linarith only [mul_le_mul hh.gap.2 ha (abs_nonneg _) hh.turn.1.le,h.scene.span,h.scene.positive]

theorem corners (h : Panel θ d (2*t) β w l)
    (hs : Sweep 50000 β X Y (notch θ d b t k)) (hk : Crossing θ d t k) :
    let g := notch θ d b t k
    Pin θ d (2*t) β w l g X Y g.start b ∧ Pin θ d (2*t) β w l g X Y g.start (b-2*t) ∧
    Pin θ d (2*t) β w l g X Y g.finish b ∧ Pin θ d (2*t) β w l g X Y g.finish (b+2*t) := by
  obtain ⟨ha,hb,hc⟩ := h.scene.inside b
  exact ⟨notch_pin h hs (.inl rfl) hb (fun _ hr => (hk.meet_start (h.scene.view hr) b).1),
    notch_pin h hs (.inl rfl) ha (fun _ hr => (hk.meet_start (h.scene.view hr) b).2.1),
    notch_pin h hs (.inr rfl) hb (fun _ hr => (hk.meet_finish (h.scene.view hr) b).1),
    notch_pin h hs (.inr rfl) hc (fun _ hr => (hk.meet_finish (h.scene.view hr) b).2.1)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Shoulder
end
