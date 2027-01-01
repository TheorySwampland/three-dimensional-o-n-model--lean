module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Shoulder.Four
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Fan.Aperture
import Mathlib.Tactic.Linarith

/-! Designated caps through each end of a diameter. The
endpoint opposite the middle disk belongs to both end disks. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Shoulder

open Real Set Metric
open Latitude (widths)
open Bow.Fan (Chart line front back Sweep band convexChart concaveChart)
open Bow.Contact (Panel)

variable {θ d b u v a c β w l : ℝ} {X Y : ℝ → Set ℂ} {p : ℝ → ℂ}

abbrev diam (θ d b a c : ℝ) := line b (front θ d b a) (back θ d b c)

theorem diameter (h : Panel θ d u β w l)
    (hs : Sweep 50000 β X Y (diam θ d b a c)) (ha : |a| ≤ u) (hc : |c| ≤ u)
    (ht : p = (diam θ d b a c).start ∨ p = (diam θ d b a c).finish)
    (hv : v ∈ band b u) (he : ∀ r ∈ widths, Fan.score θ d r (p r) v = 0) :
    Pin θ d u β w l (diam θ d b a c) X Y p v := by
  have hw := Fan.wide h.scene.base h.scene.turn b (b+a) (b+c)
  exact ⟨h,hs,fun _ hr => ⟨hw.small _ hr,(hw.size _ hr).2⟩,ht,he,
    fun _ hr => Fan.close_line (h.scene.view hr) h.scene.positive h.scene.span ha hc hv⟩

theorem front_pin (h : Panel θ d u β w l)
    (hs : Sweep 50000 β X Y (diam θ d b u c)) (hc : |c| ≤ u) :
    let g := diam θ d b u c
    Pin θ d u β w l g X Y g.start (b+u) ∧ Pin θ d u β w l g X Y g.start (b-u) := by
  have hu := h.scene.angle.1
  have he : b-u ≤ b+u := by linarith only [hu]
  have hm (v : ℝ) := diameter (p := (diam θ d b u c).start) (v := v) h hs (abs_of_pos hu).le hc (Or.inl rfl)
  exact ⟨hm _ ⟨he,le_rfl⟩ (fun _ hr => Fan.front_eq (h.scene.view hr) b u),
    hm _ ⟨le_rfl,he⟩ (fun _ hr => (Fan.ends_equal ..).trans (Fan.front_eq (h.scene.view hr) b u))⟩

theorem back_pin (h : Panel θ d u β w l)
    (hs : Sweep 50000 β X Y (diam θ d b a u)) (ha : |a| ≤ u) :
    let g := diam θ d b a u
    Pin θ d u β w l g X Y g.finish (b+u) ∧ Pin θ d u β w l g X Y g.finish (b-u) := by
  have hu := h.scene.angle.1
  have he : b-u ≤ b+u := by linarith only [hu]
  have hm (v : ℝ) := diameter (p := (diam θ d b a u).finish) (v := v) h hs ha (abs_of_pos hu).le (Or.inr rfl)
  exact ⟨hm _ ⟨he,le_rfl⟩ (fun _ hr => Fan.back_eq (h.scene.view hr) b u),
    hm _ ⟨le_rfl,he⟩ (fun _ hr => (Fan.ends_equal ..).trans (Fan.back_eq (h.scene.view hr) b u))⟩

theorem convex_pin (h : Panel θ d u β w l)
    (hs : Sweep 50000 β X Y (convexChart θ d b u)) :
    Pin θ d u β w l (convexChart θ d b u) X Y (convexChart θ d b u).start b := by
  have hu := h.scene.angle.1
  refine diameter (a := 0) (c := u) h hs (by rw [abs_zero]; exact hu.le)
    (abs_of_pos hu).le (.inl rfl) ⟨sub_le_self _ hu.le,le_add_of_nonneg_right hu.le⟩ ?_
  intro r hr
  have he := Fan.front_eq (h.scene.view hr) b 0
  rw [add_zero] at he
  exact he

theorem concave_pin (h : Panel θ d u β w l)
    (hs : Sweep 50000 β X Y (concaveChart θ d b u)) :
    Pin θ d u β w l (concaveChart θ d b u) X Y (concaveChart θ d b u).finish b := by
  have hu := h.scene.angle.1
  refine diameter (a := u) (c := 0) h hs (abs_of_pos hu).le (by rw [abs_zero]; exact hu.le)
    (.inr rfl) ⟨sub_le_self _ hu.le,le_add_of_nonneg_right hu.le⟩ ?_
  intro r hr
  have he := Fan.back_eq (h.scene.view hr) b 0
  rw [add_zero] at he
  exact he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Shoulder
end
