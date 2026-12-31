module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Pivot.Rim
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A point of depth one hundred times the slit scale is available
next to any crossing. Move this point slightly in the radial direction
to ensure it is outside the opening. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Pivot.Collar

open Metric Set
open Read.Cut (shift shift_dist shift_radial depth bed local_bed closed_inside closed_outside)
open Strong.Opening (Chart inset)
open Strong.Taper (soften soften_small soften_lower soften_upper)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {N : Set ℂ} {c x z : ℂ} {b d s : ℝ} {g : Pair N c d}

local notation "𝓜" => planeNet G.net

namespace Wide

variable (h : Wide g b)
include h

theorem deep (i : ↥g.cross.points) :
    ∃ x, dist x i.val = 100*b ∧ 50*b < depth N c d x := by
  obtain ⟨p,R,hr,hp,hg⟩ := g.circle i.val i.property
  have hp' : 0 < dist i.val p := by linarith only [hp,hr,h.large,h.pos]
  have hm : 0 < 100*b := by linarith only [h.pos]
  have test {U : Set ℂ} (he : N ∩ ball i.val (100*(1/100000)*d) =
      U ∩ ball i.val (100*(1/100000)*d)) {x : ℂ} (hx : dist x i.val = 100*b) :
      (50*b < depth N c d x ↔ closedBall x (50*b) ⊆ U) ∧ 50*b < dist x p := by
    have hi := dist_triangle i.val x p
    rw [dist_comm i.val x] at hi
    refine ⟨local_bed g.opened he ?_ ?_,by linarith only [hi,hx,hp,hr,h.large,h.pos]⟩
    · linarith only [hx,h.large,h.pos]
    linarith only [hx,dist_triangle x i.val c,g.cross.on _ i.property,
      g.cross.mid.2,h.large,h.pos]
  rcases hg with hg|hg
  · have hx : dist (Read.Cut.shift i.val p (-(100*b))) i.val = 100*b := by
      rw [shift_dist _ hp',abs_neg,abs_of_pos hm]
    obtain ⟨he,hi⟩ := test hg hx
    refine ⟨_,hx,he.mpr ((closed_inside (by linarith only [h.pos]) hi).mpr ?_)⟩
    rw [mem_ball,shift_radial hp' (by linarith only [hp,hr,h.large,h.pos])]
    linarith only [hp,h.pos]
  have hx : dist (Read.Cut.shift i.val p (100*b)) i.val = 100*b := by
    rw [shift_dist _ hp',abs_of_pos hm]
  obtain ⟨he,hi⟩ := test hg hx
  refine ⟨_,hx,he.mpr ((closed_outside (by linarith only [h.pos]) hi).mpr ?_)⟩
  rw [mem_compl_iff,mem_closedBall,not_le,shift_radial hp' (add_nonneg hp'.le hm.le)]
  linarith only [hp,h.pos]

theorem inside :
    ∃ z, b < retained g b z ∧ 8*b ≤ |cut g b z| := by
  obtain ⟨p,hp⟩ := h.hit
  obtain ⟨x,hx,hd⟩ := h.deep ⟨p,hp⟩
  change dist x p = 100*b at hx
  have ha := abs_dist_sub_le x p c
  rw [g.cross.on p hp,hx] at ha
  have hf : 0 < dist x c := by
    linarith only [(abs_le.mp ha).1,h.large,h.pos,g.cross.mid.1]
  have ht : ∃ z, dist z x ≤ 10*b ∧ 10*b ≤ |offset g z| ∧ |offset g z| ≤ 110*b := by
    rcases le_total g.cross.radius (dist x c) with hi|hi
    · refine ⟨Read.Cut.shift x c (10*b),?_,?_,?_⟩
      · rw [shift_dist _ hf,abs_of_nonneg (by linarith only [h.pos] : 0 ≤ 10*b)]
      · unfold offset
        rw [shift_radial hf (by linarith only [hf,h.pos])]
        exact le_trans (by linarith only [hi]) (le_abs_self _)
      unfold offset
      rw [shift_radial hf (by linarith only [hf,h.pos])]
      exact abs_le.mpr ⟨by linarith only [hi,h.pos],by linarith only [(abs_le.mp ha).2]⟩
    have hl : 0 ≤ dist x c + -(10*b) := by
      linarith only [(abs_le.mp ha).1,h.large,h.pos,g.cross.mid.1]
    refine ⟨Read.Cut.shift x c (-(10*b)),?_,?_,?_⟩
    · rw [shift_dist _ hf,abs_neg,abs_of_nonneg (by linarith only [h.pos] : 0 ≤ 10*b)]
    · unfold offset
      rw [shift_radial hf hl]
      exact le_trans (by linarith only [hi]) (neg_le_abs _)
    unfold offset
    rw [shift_radial hf hl]
    exact abs_le.mpr ⟨by linarith only [(abs_le.mp ha).1],by linarith only [hi,h.pos]⟩
  obtain ⟨z,hz,hl,hu⟩ := ht
  have hd' : depth N c d x ≤ depth N c d z + dist z x := by
    rw [dist_comm]
    exact infDist_le_infDist_add_dist
  refine ⟨z,lt_min (by linarith only [hd,hd',hz,h.pos]) ?_,?_⟩
  · unfold buffer
    linarith only [hu,h.pos]
  by_contra! hh
  have hi : |offset g z| ≤ 8*b := by
    rcases abs_lt.mp hh with ⟨ha,hb⟩
    unfold cut soften at ha hb
    obtain ⟨ha,-⟩ := lt_min_iff.mp ha
    rcases min_lt_iff.mp hb with hb|hb
    · refine abs_le.mpr ⟨?_,(lt_of_le_of_lt (le_max_left _ _) hb).le⟩
      rcases lt_max_iff.mp ha with ha|ha
      · exact ha.le
      linarith only [ha,h.pos,(abs_le.mp hu).2]
    linarith only [hb,h.pos,(abs_le.mp hu).1]
  linarith only [hi,hl,h.pos]

theorem outside : ∃ z, retained g b z ≤ 0 ∧ |cut g b z| < 110*b := by
  obtain ⟨z,hz⟩ := h.hit
  obtain ⟨p,R,hr,he,hg⟩ := g.circle z hz
  have hi : z ∈ ball z (100*(1/100000)*d) := mem_ball_self (by have := g.size; positivity)
  refine ⟨z,le_of_not_gt fun hu => ?_,soften_small h.pos ?_⟩
  · have hn := (retained_part g b (show z ∈ inset (retained g b) 0 from hu)).1
    rcases hg with hg|hg
    · have hp := show z ∈ ball p R ∩ ball z (100*(1/100000)*d) from hg ▸
        (show z ∈ N ∩ ball z (100*(1/100000)*d) from ⟨hn,hi⟩)
      exact (mem_ball.mp hp.1).ne he
    have hp := show z ∈ (closedBall p R)ᶜ ∩ ball z (100*(1/100000)*d) from hg ▸
      (show z ∈ N ∩ ball z (100*(1/100000)*d) from ⟨hn,hi⟩)
    exact hp.1 (mem_closedBall.mpr he.le)
  unfold offset
  rw [g.cross.on _ hz,sub_self,abs_zero]
  linarith only [h.pos]

theorem chart (m : Seamless 𝓜) : Chart 𝓜 (retained g b) (cut g b) 48 b :=
  ⟨h.pos,retained_lip g b,cut_lip g b,
    isBounded_ball.subset ((retained_part g b).trans inter_subset_right),
    fun _ => h.near,h.inside,h.outside,fun _ hs => h.retained_rim m hs,
    fun _ _ => cut_rim g m b _⟩

end Wide
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Pivot.Collar
end
