module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Orbit.Tips
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Pivot.Move
import Mathlib.Tactic.Linarith

/-! Sweep the entire meridian. Intersecting the rotated half
plane with the final one makes the swept regions monotone. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Orbit

open Set Metric
open Pivot (swing swing_open spin spin_image spin_norm Band short)

def scene (W : Set ℂ) (t : ℝ) := (swing bottom t ∩ W) ∩ roof

structure Arc (W L R Y : Set ℂ) (d s : ℝ) : Prop where
  lower : L ⊆ R
  contained : R ⊆ bottom
  full : bottom \ closure Y ⊆ R
  apart : Disjoint R Y
  near : Disjoint Y (ball 0 (2*s))
  far : Disjoint (J '' Y) (ball 0 (2*s))
  time : 0 < d
  during : d ≤ turn/4
  band : Band bottom Y 1 d
  visible : ∀ t ∈ Icc 0 turn, swing Y t ⊆ W
  aligned : ∀ t ∈ Icc 0 turn, swing R t ∩ W ⊆ swing L t

variable {W L R Y : Set ℂ} {d s t : ℝ}

theorem J_swing_image (Y : Set ℂ) (t : ℝ) :
    J '' swing Y t = swing (J '' Y) t := by
  rw [J_image,J_image]
  ext z
  simp only [swing,mem_preimage,J_spin]

theorem swing_far (t : ℝ) (h : Disjoint Y (ball 0 (2*s))) :
    Disjoint (swing Y t) (ball 0 (2*s)) := by
  rw [← Pivot.swing_ball t]
  exact h.preimage _

theorem time_short (ht : t ∈ Icc 0 turn) : t ∈ short :=
  ⟨ht.1,ht.2.trans turn_short.2⟩

theorem scene_mono (W : Set ℂ) : MonotoneOn (scene W) (Icc 0 turn) := by
  intro a ha b hb hab z hz
  refine ⟨⟨?_,hz.1.2⟩,hz.2⟩
  rcases le_total z.re 0 with hx|hx
  · exact (bottom_shallow (‖z‖+1)).left (by linarith) (time_short hb)
      turn_short hb.2 hx hz.2
  exact (bottom_shallow (‖z‖+1)).right (by linarith) (time_short ha)
    (time_short hb) hab hx hz.1.1

namespace Arc

variable (p : Arc W L R Y d s)
include p

theorem size : d ∈ Ioc (0:ℝ) (1/100) :=
  ⟨p.time,by linarith only [p.during,turn_short.2]⟩

theorem active (ht : t ∈ Icc d (turn-d)) : t ∈ Icc 0 turn :=
  ⟨p.time.le.trans ht.1,by linarith only [p.time,ht.2]⟩

theorem near_equal (t : ℝ) :
    swing R t ∩ ball 0 (2*s) = swing bottom t ∩ ball 0 (2*s) := by
  refine Subset.antisymm (fun _ h => ⟨p.contained h.1,h.2⟩) ?_
  intro z hz
  have hu := p.near.closure_left isOpen_ball
  exact ⟨p.full ⟨hz.1,fun h => disjoint_left.mp hu h
    (mem_ball_zero_iff.mpr ((spin_norm (-t) z).trans_lt (mem_ball_zero_iff.mp hz.2)))⟩,hz.2⟩

theorem far_equal (t : ℝ) :
    (J '' swing R t) ∩ ball 0 (2*s) = swing bottom t ∩ ball 0 (2*s) := by
  rw [J_image]
  refine Subset.antisymm (fun z h => ⟨(J_swing t z).mp (p.contained h.1),h.2⟩) ?_
  intro z hz
  have he := (J_swing t z).mpr hz.1
  have hn : z ≠ 0 := by
    intro hh
    have hi : (spin (-t) z).im < 0 := hz.1
    simp [hh,spin] at hi
  refine ⟨p.full ⟨he,fun h => ?_⟩,hz.2⟩
  have hm : spin (-t) (J z) ≠ 0 := by
    rw [← norm_ne_zero_iff,spin_norm]
    exact norm_ne_zero_iff.mpr (J_ne hn)
  have hu := mem_closure_image (J_continuous hm) h
  rw [J_spin,J_twice] at hu
  exact disjoint_left.mp (p.far.closure_left isOpen_ball) hu
    (mem_ball_zero_iff.mpr ((spin_norm (-t) z).trans_lt (mem_ball_zero_iff.mp hz.2)))

theorem prior (ht : t ∈ Icc d (turn-d)) :
    scene W (t-d) ⊆ swing R t ∩ W ∩ roof := by
  have hi := (p.band.before (bottom_shallow 1) p.size t).closure_right (swing_open bottom_open _)
  intro z hz
  have hh := scene_mono W ⟨sub_nonneg.mpr ht.1,by linarith only [p.time,ht.2]⟩
    (p.active ht) (sub_le_self _ p.time.le) hz
  exact ⟨⟨p.full ⟨hh.1.1,fun h => disjoint_left.mp hi hz.1.1 (Pivot.swing_closure t h)⟩,
    hz.1.2⟩,hz.2⟩

theorem cover (ht : t ∈ Icc d (turn-d)) : swing R t ∩ W ⊆ bottom ∪ roof := by
  intro z hz
  have h : z ∈ swing bottom t := p.contained hz.1
  have hu := p.active ht
  rcases le_total z.re 0 with hx|hx
  · left
    rw [← Pivot.swing_zero bottom]
    exact (bottom_shallow (‖z‖+1)).left (by linarith) ⟨le_rfl,by norm_num⟩
      (time_short hu) hu.1 hx h
  exact .inr ((bottom_shallow (‖z‖+1)).right (by linarith)
    (time_short hu) turn_short hu.2 hx h)

theorem late (ht : t ∈ Icc d (turn-d)) :
    swing R t ∩ W ∩ roof ⊆ scene W (t+d) :=
  fun _ hz => scene_mono W (p.active ht)
    ⟨add_nonneg (p.active ht).1 p.time.le,le_sub_iff_add_le.mp ht.2⟩
    (le_add_of_nonneg_right p.time.le) ⟨⟨p.contained hz.1.1,hz.1.2⟩,hz.2⟩

theorem paid (ht : t ∈ Icc d (turn-d)) : swing Y t ⊆ scene W (t+d) := by
  have hu := p.active ht
  intro z hz
  have h := p.band.after (bottom_shallow 1) p.size t hz
  have ha := le_sub_iff_add_le.mp ht.2
  refine ⟨⟨h,p.visible t hu hz⟩,(bottom_shallow (‖z‖+1)).right (by linarith)
    (time_short ⟨add_nonneg hu.1 p.time.le,ha⟩) turn_short ha ?_ h⟩
  have hx := p.band.right _ hz
  rw [spin_norm] at hx
  have he := Pivot.spin_delta_re (-t) z
  rw [abs_neg,abs_of_nonneg hu.1] at he
  linarith only [hx,(abs_le.mp he).2,norm_nonneg z,
    mul_le_mul_of_nonneg_right (time_short hu).2 (norm_nonneg z)]

end Arc
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Orbit
end
