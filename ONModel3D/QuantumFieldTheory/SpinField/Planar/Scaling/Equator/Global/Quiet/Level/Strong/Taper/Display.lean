module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Taper.Window
import Mathlib.Tactic.Linarith

/-! The two windows for a central reading have circular
shoulders, disjoint frames and enough room to display the shell. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong.Taper

open Real Set Metric
open Strong.Chord
open Hinge (wall)
open scoped ENNReal

variable {p s b t r v e a : ℝ} {z : ℂ}


open Strong.Opening (exterior exterior_open inset)

def view (p b s e : ℝ) := ball (hub p b e) (500*b) ∩ slit p b s

namespace Wide

variable (h : Wide p b)

include h

theorem local_sides (he : |e| = 1) (hs : s ∈ Ioo (0:ℝ) b) :
    Edge.Sides (exterior (slit p b s)) (hub p b e) 1 (1000*b) := by
  have hu := h.hub_site he
  have ht : s ∈ Icc (0:ℝ) (1000*b/100) := ⟨hs.1.le,by linarith only [h.pos,hs.2]⟩
  have hf := fun z => h.exterior_frame (z := z) he hs.1
  refine ⟨hu.pos,exterior_open _,?_,?_⟩
  · intro z hz hd
    have hd' : dist z (hub p b e) < 24*(1000*b) := by linarith only [hd,h.pos]
    have hh := frontier_local isOpen_ball (mem_ball.mpr hd') hf hz
    rw [frontier_ball _ (add_pos (span_pos h.size) hs.1).ne'] at hh
    rw [real_im hu.real]
    exact hu.root_flat abs_one hd'.le ht (mem_sphere.mp hh)
  intro u hunit
  refine hu.shoulder hunit abs_one ht (.inl ?_)
  ext z
  rw [mem_inter_iff,mem_inter_iff]
  by_cases hz : z ∈ Edge.band (hub p b e) 1 (1000*b) u
  · rw [hf z (mem_ball.mpr (band_frame hunit hu.pos hz))]
  simp [hz]

theorem remote (he : |e| = 1) (hs : 0 < s) :
    Disjoint (slit p b s \ closure (inset (distance p) s)) (frame p b e) :=
  Set.disjoint_left.mpr fun _ hz h' => hz.2 (subset_closure ((h.slit_frame he hs h').mp hz.1))

theorem within (s e : ℝ) : view p b s e ⊆ frame p b e ∩ slit p b s :=
  inter_subset_inter (ball_subset_ball (by linarith only [h.pos])) Subset.rfl

theorem view_small (s e : ℝ) : view p b s e ⊆ closedBall (hub p b e) (6*(1000*b)) :=
  inter_subset_left.trans ((ball_subset_ball
    (by linarith only [h.pos] : 500*b ≤ 6*(1000*b))).trans ball_subset_closedBall)

theorem apart (he : |e| = 1) : Disjoint (frame p b e) (frame p b (-e)) := by
  have hh : hub p b (-e) = -hub p b e := by
    rw [hub,hub,pivot,pivot,neg_mul,Complex.ofReal_neg]
  have hd : dist (hub p b e) (hub p b (-e)) = 2*center p b := by
    rw [dist_eq_norm,hh,sub_neg_eq_add,← two_smul ℝ,norm_smul,
      Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2),h.hub_norm he]
  refine Set.disjoint_left.mpr fun z hz hh' => ?_
  have hu := dist_triangle (hub p b e) z (hub p b (-e))
  rw [hd,dist_comm (hub p b e)] at hu
  linarith only [hu,mem_ball.mp hz,mem_ball.mp hh',h.positive,h.pos]

theorem covered (hs : s ∈ Ioo (0:ℝ) b) (hd : s < distance p z)
    (hu : distance p z ≤ s+8*b) (hc : |cut p b z| ≤ 51*b) :
    z ∈ view p b s 1 ∨ z ∈ view p b s (-1) := by
  have hi : z ∈ slit p b s := Strong.Opening.inset_enlarged hd
  obtain ⟨hx,hy⟩ := h.shell_position ⟨hs.1.trans hd,
    by linarith only [hu,hs.2]⟩ hc
  rcases le_total 0 z.re with h'|h'
  · refine .inl ⟨mem_ball.mpr ((pivot_dist abs_one (center p b) z).trans_lt ?_),hi⟩
    rw [one_mul]
    rw [abs_of_nonneg h'] at hx
    linarith only [hx,hy,h.pos]
  refine .inr ⟨mem_ball.mpr ((pivot_dist (by norm_num : |(-1:ℝ)| = 1) (center p b) z).trans_lt
    ?_),hi⟩
  rw [neg_one_mul]
  rw [abs_of_nonpos h'] at hx
  linarith only [hx,hy,h.pos]

end Wide

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong.Taper
end
