module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Taper.Progress
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Taper.Step
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Edge.Result
import Mathlib.Tactic.Linarith

/-! The outside observer misses the whole frame, including
the final step when the moving endpoint reaches the deleted ball. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong.Taper

open Real Set Metric
open Strong.Chord
open Hinge (wall)
open scoped ENNReal

variable {p s b t r v e a : ℝ} {z : ℂ}


theorem pivot_gap (he : |e| = 1) (hr : r ≤ p) :
    dist (pivot e r) (Chord.endpoint p e) = p-r := by
  rw [dist_comm,dist_eq_norm,pivot,Chord.endpoint,← Complex.ofReal_sub,← mul_sub,
    Complex.norm_real,Real.norm_eq_abs,abs_mul,he,one_mul,abs_of_nonneg (sub_nonneg.mpr hr)]

theorem Step.remote (h : Step p t e a r v s) :
    Disjoint (observer p t) (ball (pivot e r) (24*s)) := by
  refine Set.disjoint_left.mpr fun z hz hc => ?_
  have hd := mem_ball.mp hc
  rcases hz with hz|hz
  · exact hz (subset_closure (h.site.inside hd.le))
  rcases h.right with h'|h'
  · have hh := dist_triangle z (pivot e r) 0
    rw [dist_zero_right,dist_zero_right,pivot_norm h.unit h.base] at hh
    linarith only [outer_bound h.site.size hz.1.1,Complex.abs_re_le_norm z,hd,hh,h']
  have hj : z ∉ closure (patch p e t) := by
    rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp h.unit with he|he
    · rw [he]; exact hz.1.2
    rw [he]; exact hz.2
  have hp := h.site.center
  rw [pivot_norm h.unit h.base] at hp
  exact hj (subset_closure (mem_ball.mpr ((dist_triangle z (pivot e r) (Chord.endpoint p e)).trans_lt
    (by rw [pivot_gap h.unit hp]; linarith only [h'.1,h'.2,h.site.pos,hd]))))

open UniqueCFT.Entropy.PulseWord.Algebra (Vacuum Cyclic chargeAt join Apart)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Modular.Inclusion (Ground)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {ξ : ℝ → H} {x : H} {T d C : ℝ}

local notation "𝓜" => planeNet G.net


open UniqueCFT.Entropy.PulseWord.Algebra (chargeAt_le_of_interval join_le le_join_right anti)
open Strong.Opening (frameCharge separate_frame)
open Refined.Cell (Seam)

variable {N V Z F : Set ℂ}

theorem local_cost (m : Seamless 𝓜) (hx : ‖x‖ = 1) (hn : IsOpen N)
    (hf : IsOpen F) (hs : Seam 𝓜 (frontier F)) (hd : Disjoint N V)
    (hz : Disjoint Z F) (hi : V ⊆ F) :
    chargeAt x (𝓜 N) (join (𝓜 N) (𝓜 Z)) (𝓜 V) ≤ frameCharge x 𝓜 N F V := by
  have hm := m.planar
  have hu : Apart (𝓜 F).commutant (𝓜 V) := anti (hm.isotone hi)
  exact chargeAt_le_of_interval hx (hm.isotone inter_subset_left)
    (join_le.mpr ⟨separate_frame m hn hf hs,(hm.locality hz).trans (le_join_right _ _)⟩)
    (hm.locality hd) ((hm.locality (hd.mono_left inter_subset_left)).join_left hu)

variable [TopologicalSpace.SeparableSpace H]

theorem Step.cost (h : Step p t e a r v s) (m : Seamless 𝓜) (hr : Corner.Rotations G ξ)
    (hx : Vacuum x) (hh : Edge.Measures x 𝓜 1000000 b (1/100000) 2 C)
    (hs : 24*s ≤ 1000000*b) :
    score x 𝓜 p t e a v ≤ score x 𝓜 p t e a r + ENNReal.ofReal C := by
  have hc : ‖pivot e r‖ ≤ 4 := by linarith only [h.site.center,h.site.size.2]
  have hi := h.slab_inside.trans (closedBall_subset_ball
    (by linarith only [h.site.pos] : 6*s < 24*s))
  refine (progress m hr hx h.site.size h.unit h.next).trans (add_le_add le_rfl ?_)
  exact (local_cost m hx.unit (shown_open _ _ _ _) isOpen_ball
    (Refined.Cell.disk m (pivot e r) (show 0 < 24*s by linarith only [h.site.pos])) slab_inter h.remote hi).trans
    (h.shoulders.fee hh hc hs (slab_open _ _ _ _) h.slab_inside slab_inter)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong.Taper
end
