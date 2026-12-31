module

import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Hinge.Tip

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Pivot.Slit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Pivot.Round
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Taper.Window
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Endpoints for radial cuts of large frames. The displaced marks
retain their original separation and each new frame sees exactly one
offset of a true circle. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Pivot.Collar

open Metric Set
open Read.Cut (depth bed)
open Strong.Hinge (outside_disjoint)
open Strong.Opening (Chart inset inset_open lip_total enlarged exterior exterior_open
  Endpoints frameCharge endpointSum)
open Strong.Taper (exterior_local soften_small)
open Strong.Edge (Measures)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open scoped ENNReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {x : H} {N : Set ℂ} {c z : ℂ} {b d s C : ℝ} {g : Pair N c d}

local notation "𝓜" => planeNet G.net

def aperture (g : Pair N c d) (b s : ℝ) := enlarged (retained g b) (cut g b) b s

theorem aperture_open (g : Pair N c d) (b s : ℝ) : IsOpen (aperture g b s) :=
  inset_open (lip_total (retained_lip g b) (cut_lip g b)).continuous _

variable (v : g.Marks s)

def frame (b : ℝ) (i : ↥g.cross.points) := ball (v i).point (24*(999*b))

def view (b : ℝ) (i : ↥g.cross.points) :=
  ball (v i).point (6*(999*b)) ∩ aperture g b s

theorem within (hb : 0 < b) (i : ↥g.cross.points) :
    view v b i ⊆ frame v b i ∩ aperture g b s :=
  inter_subset_inter (ball_subset_ball (by linarith only [hb])) Subset.rfl

namespace Wide

variable (h : Wide g b) (hs : s ∈ Ioo 0 b) {i : ↥g.cross.points}
include h hs

theorem frame_offset (hz : z ∈ frame v b i) : |offset g z| ≤ 24000*b := by
  have ht := abs_dist_sub_le z i.val c
  rw [g.cross.on _ i.property] at ht
  exact ht.trans ((dist_triangle z (v i).point i.val).trans (by
    linarith only [(v i).close,hs.2,h.pos,show dist z (v i).point < 24*(999*b) from hz]))

theorem aperture_frame (hz : z ∈ frame v b i) :
    z ∈ aperture g b s ↔ s < retained g b z := by
  have hu : |cut g b z| < 110*b := soften_small h.pos (h.frame_offset v hs hz)
  change s < max (retained g b z) (|cut g b z|-110*b) ↔ _
  exact ⟨fun h' => (lt_max_iff.mp h').resolve_right
    (by linarith only [hu,hs.1]),lt_max_of_lt_left⟩

theorem frame_side (hz : z ∈ frame v b i) : z ∈ aperture g b s ↔ z ∈ (v i).side := by
  rw [h.aperture_frame v hs hz,retained,lt_min_iff,
    and_iff_left (show s < buffer g b z by
      unfold buffer
      linarith only [h.frame_offset v hs hz,h.pos,hs.2])]
  have hh : dist z (v i).point < 1/100000*d := by
    linarith only [show dist z (v i).point < 24*(999*b) from hz,h.large,h.pos]
  have hi := Set.ext_iff.mp (v i).local_eq z
  simpa only [mem_inter_iff,mem_ball,hh,and_true,bed,mem_ofPred_eq] using hi

theorem frame_exact (i : ↥g.cross.points) :
    exterior (aperture g b s) ∩ frame v b i = exterior (v i).side ∩ frame v b i := by
  ext z
  rw [mem_inter_iff,mem_inter_iff]
  exact and_congr_left fun hz => exterior_local isOpen_ball hz (fun _ => h.frame_side v hs)

theorem frame_pair (i : ↥g.cross.points) :
    ∃ u, Strong.Edge.Sides (exterior (aperture g b s)) (v i).point u (999*b) := by
  have hr : 1000*(999*b) ≤ (v i).radius := by linarith only [(v i).room,h.large,h.pos]
  have hp : 0 < (v i).radius := by linarith only [hr,h.pos]
  refine round_sides (by linarith only [h.pos]) (exterior_open _) hr (v i).edge ?_
  have he := h.frame_exact v hs i
  rcases (v i).shape with hf|hf
  · rw [hf,exterior,exterior,closure_ball _ hp.ne'] at he
    exact .inr he
  rw [hf,exterior,exterior,closure_compl,interior_closedBall _ hp.ne',compl_compl] at he
  exact .inl he

theorem frame_norm (i : ↥g.cross.points) : ‖(v i).point‖ ≤ 4 := by
  have ha := dist_triangle (v i).point i.val c
  rw [(v i).close,g.cross.on _ i.property] at ha
  have hb := dist_triangle (v i).point c 0
  rw [dist_zero_right,dist_zero_right] at hb
  linarith only [ha,hb,h.center,h.large,h.small,g.cross.mid.2,hs.2]

theorem frame_apart (i j : ↥g.cross.points) (hi : i ≠ j) :
    Disjoint (frame v b i) (frame v b j) := by
  refine disjoint_left.mpr fun z hz hy => ?_
  have ha := g.separated i.val i.property j.val j.property (fun h => hi (Subtype.ext h))
  have hb := dist_triangle i.val (v i).point z
  rw [dist_comm i.val (v i).point,dist_comm (v i).point z] at hb
  linarith only [ha,hb,h.pos,h.large,(v i).close,(v j).close,hs.2,
    dist_triangle i.val z j.val,dist_triangle z (v j).point j.val,
    show dist z (v i).point < 24*(999*b) from hz,
    show dist z (v j).point < 24*(999*b) from hy]

theorem endpoints (m : Seamless 𝓜) :
    Endpoints 𝓜 (retained g b) (cut g b) b s (frame v b) (view v b) := by
  refine ⟨⟨fun _ => isOpen_ball,fun i => Refined.Cell.disk m (v i).point
    (show 0 < 24*(999*b) by linarith only [h.pos]),
    fun _ => isOpen_ball.inter (aperture_open g b s),within v h.pos,?_,?_⟩,?_⟩
  · intro i
    exact disjoint_left.mpr fun _ hz hf =>
      hz.2 (subset_closure ((h.aperture_frame v hs hf).mp hz.1))
  · intro i j hi
    exact (h.frame_apart v hs i j hi).symm.mono_left
      ((within v h.pos j).trans inter_subset_left)
  intro z hd hu hc
  obtain ⟨i,hi⟩ := h.display hs hc hd hu
  refine ⟨i,mem_ball.mpr ?_,Strong.Opening.inset_enlarged hd⟩
  have ht := dist_triangle z i.val (v i).point
  rw [dist_comm i.val,(v i).close] at ht
  linarith only [hi,hs.2,ht,h.pos]

theorem fee (hp : Measures x 𝓜 (10^14) b (1/100000) 2 C) (i : ↥g.cross.points) :
    frameCharge x 𝓜 (exterior (aperture g b s)) (frame v b i) (view v b i) ≤
      ENNReal.ofReal C := by
  obtain ⟨u,hu⟩ := h.frame_pair v hs i
  exact hu.fee hp (h.frame_norm v hs i) (by linarith only [h.pos])
    (isOpen_ball.inter (aperture_open g b s)) (inter_subset_left.trans ball_subset_closedBall)
    ((outside_disjoint _).mono_right inter_subset_right)

theorem cost (hc : 0 ≤ C) (hp : Measures x 𝓜 (10^14) b (1/100000) 2 C) :
    endpointSum x 𝓜 (retained g b) (cut g b) b s (frame v b) (view v b) ≤
      ENNReal.ofReal (2*C) := by
  refine (Finset.sum_le_sum (s := Finset.univ) fun i _ => h.fee v hs hp i).trans ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_coe,nsmul_eq_mul,← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by exact_mod_cast g.count) hc)

end Wide
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Pivot.Collar
end
