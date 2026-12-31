module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Taper.Step
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Taper.Shell
import Mathlib.Tactic.Linarith

/-! Inside either frame the displaced condition has a single
circular boundary. Taking the exterior reverses the inequality. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong.Taper

open Real Set Metric
open Strong.Chord
open Hinge (wall)
open scoped ENNReal

variable {p s b t r v e a : ℝ} {z : ℂ}


open Strong.Opening (exterior exterior_open)
variable {A B F : Set ℂ}

theorem closure_local (hf : IsOpen F) (hz : z ∈ F)
    (h : ∀ y ∈ F, y ∈ A ↔ y ∈ B) : z ∈ closure A ↔ z ∈ closure B := by
  have hh (U : Set ℂ) : z ∈ closure U ↔ z ∈ closure (U ∩ F) := by
    refine ⟨fun hu => _root_.mem_closure_iff.mpr ?_,
      fun hu => closure_mono inter_subset_left hu⟩
    intro V hv hi
    obtain ⟨y,⟨hy,hs⟩,ht⟩ := _root_.mem_closure_iff.mp hu _ (hv.inter hf) ⟨hi,hz⟩
    exact ⟨y,hy,ht,hs⟩
  have he : A ∩ F = B ∩ F := by
    ext y
    by_cases hy : y ∈ F
    · simp only [mem_inter_iff,h y hy]
    simp [hy]
  rw [hh A,hh B,he]

theorem frontier_local (hf : IsOpen F) (hz : z ∈ F)
    (h : ∀ y ∈ F, y ∈ A ↔ y ∈ B) (ha : z ∈ frontier A) : z ∈ frontier B := by
  refine ⟨(closure_local hf hz h).mp ha.1,fun h' => ha.2 ?_⟩
  exact interior_maximal (show interior B ∩ F ⊆ A from
    fun y hy => (h y hy.2).mpr (interior_subset hy.1)) (isOpen_interior.inter hf) ⟨h',hz⟩

theorem exterior_local (hf : IsOpen F) (hz : z ∈ F)
    (h : ∀ y ∈ F, y ∈ A ↔ y ∈ B) : z ∈ exterior A ↔ z ∈ exterior B :=
  not_congr (closure_local hf hz h)

open Strong.Opening (enlarged inset)

def hub (p b e : ℝ) := pivot e (center p b)

def frame (p b e : ℝ) := ball (hub p b e) (24*(1000*b))

def slit (p b s : ℝ) := enlarged (distance p) (cut p b) b s

theorem open_slit (p b s : ℝ) : IsOpen (slit p b s) :=
  Strong.Opening.inset_open (Strong.Opening.lip_total (distance_lip p) (cut_lip p b)).continuous _

namespace Wide

variable (h : Wide p b)
include h

theorem hub_norm (he : |e| = 1) : ‖hub p b e‖ = center p b :=
  pivot_norm he (by linarith only [h.positive,h.pos])

theorem hub_site (he : |e| = 1) : Site p (hub p b e) (1000*b) := by
  refine ⟨h.size,pivot_im _ _,(h.hub_norm he).le.trans h.center_le,?_,?_,?_⟩
  · rw [h.hub_norm he,center]
    linarith only [h.pos]
  · linarith only [h.pos]
  linarith only [h.room,h.pos]

theorem box_at (he : |e| = 1) : box p b (hub p b e) = 0 := by
  rw [box,hub,pivot_im,abs_zero,pivot,Complex.ofReal_re,abs_mul,he,one_mul,
    abs_of_pos (by linarith only [h.positive,h.pos] : 0 < center p b),sub_self,
    max_eq_left (by linarith only [h.size.1] : 0-p/2 ≤ 0)]

theorem norm_frame (he : |e| = 1) (hz : z ∈ frame p b e) : ‖z‖ ≤ p := by
  have hi := dist_triangle z (hub p b e) 0
  rw [dist_zero_right,dist_zero_right,h.hub_norm he,center] at hi
  linarith only [hi,h.pos,show dist z (hub p b e) < 24*(1000*b) from hz]

theorem slit_frame (he : |e| = 1) (hs : 0 < s) (hz : z ∈ frame p b e) :
    z ∈ slit p b s ↔ s < distance p z := by
  have hv := (box_lip p b).dist_le_mul z (hub p b e)
  rw [h.box_at he,Real.dist_eq,sub_zero] at hv
  have hi : |box p b z| ≤ dist z (hub p b e) := by simpa using hv
  have hu : |cut p b z| < 110*b :=
    soften_small h.pos (hi.trans (by
      linarith only [show dist z (hub p b e) < 24*(1000*b) from hz]))
  change s < max (distance p z) (|cut p b z|-110*b) ↔ _
  exact ⟨fun h' => (lt_max_iff.mp h').resolve_right
    (by linarith only [hu,hs]),lt_max_of_lt_left⟩

theorem exterior_frame (he : |e| = 1) (hs : 0 < s) (hz : z ∈ frame p b e) :
    z ∈ exterior (slit p b s) ↔ z ∈ ball (pole p 1) (span p+s) := by
  have hh (y) (hy : y ∈ frame p b e) :
      y ∈ slit p b s ↔ y ∈ (closedBall (pole p 1) (span p+s))ᶜ := by
    rw [h.slit_frame he hs hy,signed h.size (h.norm_frame he hy),mem_compl_iff,
      mem_closedBall,not_le,lt_sub_iff_add_lt,add_comm]
  rw [exterior_local isOpen_ball hz hh,exterior,closure_compl,
    interior_closedBall _ (add_pos (span_pos h.size) hs).ne',compl_compl]

end Wide

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong.Taper
end
