module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Pivot.Gate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Read.Cut.Mark
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Taper.Rim
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A radial slit only retains a collar of the condition. Near the
transverse circle a point of small depth is necessarily close to one
of the given round crossings. No regularity at the centre is used. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Pivot.Collar

open Metric Set
open Read.Cut (depth bed bed_zero bed_subset continuous_depth Mark)
open Strong.Opening (lip_shift lip_abs inset)
open Strong.Taper (soften soften_small soften_lower soften_upper)
open Refined.Cell (Seam rim_inter)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)

abbrev Pair (N : Set ℂ) (c : ℂ) (d : ℝ) := Read.Cut.Chart N c d (1/100000) 2

variable {N : Set ℂ} {c x z : ℂ} {b d s : ℝ}

structure Wide (g : Pair N c d) (b : ℝ) : Prop where
  pos : 0 < b
  large : 10^14*b ≤ d
  small : d ≤ 1
  center : ‖c‖ ≤ 3
  hit : g.cross.points.Nonempty

variable (g : Pair N c d)

def offset (z : ℂ) := dist z c - g.cross.radius

def cut (b : ℝ) (z : ℂ) := soften b (offset g z)

def buffer (b : ℝ) (z : ℂ) := 300000*b - |offset g z|

def retained (b : ℝ) (z : ℂ) := min (depth N c d z) (buffer g b z)

theorem offset_lip : LipschitzWith 1 (offset g) := by
  apply lip_shift _ g.cross.radius
  exact LipschitzWith.of_dist_le_mul fun x y => by
    simpa only [Real.dist_eq,NNReal.coe_one,one_mul] using abs_dist_sub_le x y c

theorem buffer_lip (b : ℝ) : LipschitzWith 1 (buffer g b) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  have hh := (lip_abs (offset_lip g)).dist_le_mul x y
  rw [Real.dist_eq] at hh
  rw [Real.dist_eq,buffer,buffer,sub_sub_sub_cancel_left,abs_sub_comm]
  exact hh

theorem retained_lip (b : ℝ) : LipschitzWith 1 (retained g b) := by
  have h : LipschitzWith 1 (depth N c d) := lipschitz_infDist_pt _
  change LipschitzWith 1 (fun z => min (depth N c d z) (buffer g b z))
  simpa only [max_self] using h.min (buffer_lip g b)

theorem cut_lip (b : ℝ) : LipschitzWith 1 (cut g b) := by
  have hf := offset_lip g
  have hi : LipschitzWith 1 (fun z => offset g z / 1000) := by
    refine LipschitzWith.of_dist_le_mul fun x y => le_trans ?_ (hf.dist_le_mul x y)
    rw [Real.dist_eq,Real.dist_eq,← sub_div,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 1000)]
    linarith only [abs_nonneg (offset g x-offset g y)]
  unfold cut soften
  simpa only [max_self,sub_neg_eq_add] using
    (hf.max (lip_shift hi (60*b))).min (lip_shift hi (-(60*b)))

theorem retained_eq (b : ℝ) (s : ℝ) :
    inset (retained g b) s = bed N c d s ∩ inset (buffer g b) s := by
  ext z
  simp only [inset,retained,bed,mem_inter_iff,mem_ofPred_eq,lt_min_iff]

theorem retained_zero (b : ℝ) :
    inset (retained g b) 0 = N ∩ ball c d ∩ inset (buffer g b) 0 := by
  rw [retained_eq,bed_zero g.opened]

theorem retained_part (b : ℝ) : inset (retained g b) 0 ⊆ N ∩ ball c d := by
  rw [retained_zero]
  exact inter_subset_left

variable {g}

namespace Wide

variable (h : Wide g b)
include h

theorem near (hz : cut g b z ≤ 120*b) : ‖z‖ ≤ 48 := by
  have ha : dist z c - g.cross.radius < 200000*b :=
    lt_of_not_ge fun hl => hz.not_gt (soften_lower h.pos hl)
  rw [← dist_zero_right]
  have hi := dist_triangle z c 0
  rw [dist_zero_right c] at hi
  linarith only [hi,h.center,h.large,h.pos,h.small,g.cross.mid.2,ha]

theorem window (hz : |cut g b z| ≤ 120*b) :
    0 < buffer g b z ∧ dist z c < d := by
  have hl : -(200000*b) < offset g z :=
    lt_of_not_ge fun hh => (abs_le.mp hz).1.not_gt (soften_upper h.pos hh)
  have hu : offset g z < 200000*b :=
    lt_of_not_ge fun hh => (abs_le.mp hz).2.not_gt (soften_lower h.pos hh)
  have ha := abs_lt.mpr ⟨hl,hu⟩
  unfold offset at hu
  exact ⟨sub_pos.mpr (ha.trans (by linarith only [h.pos])),
    by linarith only [hu,g.cross.mid.2,h.pos,h.large]⟩

theorem near_mark (hz : |offset g z| ≤ 300000*b)
    (hp : 0 < depth N c d z) (hs : depth N c d z ≤ 10*b) :
    ∃ i : ↥g.cross.points, dist z i.val ≤ depth N c d z +
      g.cross.C*(|offset g z| + depth N c d z) := by
  have hi := bed_subset g.opened le_rfl (show z ∈ bed N c d 0 from hp)
  obtain ⟨w,hw,he⟩ := exists_mem_frontier_infDist_compl_eq_dist hi (Read.Cut.proper N c d)
  change depth N c d z = dist z w at he
  have hh : |dist w c - g.cross.radius| ≤ |offset g z| + depth N c d z := by
    have ht := abs_dist_sub_le w z c
    rw [dist_comm w z] at ht
    unfold offset
    rw [← sub_add_sub_cancel (dist w c) (dist z c) g.cross.radius]
    exact (abs_add_le _ _).trans (by rw [add_comm,he]; exact add_le_add le_rfl ht)
  have hm : |dist w c - g.cross.radius| < g.cross.margin := by
    linarith only [hh,hz,hs,g.margin,h.large,h.pos]
  have hn : w ∈ frontier N := by
    rcases frontier_inter_subset _ _ hw with hw|hw
    · exact hw.1
    have hr := mem_sphere.mp (frontier_ball_subset_sphere hw.2)
    exfalso
    linarith only [hr,(abs_lt.mp hm).2,g.cross.thin.2,g.cross.mid.2,g.size]
  obtain ⟨p,hp',hu⟩ := g.cross.near w hn hm
  refine ⟨⟨p,hp'⟩,(dist_triangle z w p).trans ?_⟩
  exact add_le_add he.ge (hu.trans (mul_le_mul_of_nonneg_left hh g.cross.pos.le))

theorem shell (hz : |offset g z| ≤ 300000*b)
    (hp : 0 < depth N c d z) (hs : depth N c d z ≤ 10*b) :
    ∃ i : ↥g.cross.points, dist z i.val ≤ 40000000*b := by
  obtain ⟨i,hi⟩ := h.near_mark hz hp hs
  have hc : g.cross.C ≤ 99 := by linarith only [g.slope]
  refine ⟨i,?_⟩
  linarith only [hi,mul_le_mul hc (add_le_add hz hs)
    (add_nonneg (abs_nonneg _) hp.le) (by norm_num),hs,h.pos]

theorem display (hs : s ∈ Ioo 0 b) (hz : |cut g b z| ≤ 51*b)
    (hp : s < retained g b z) (hu : retained g b z ≤ s+8*b) :
    ∃ i : ↥g.cross.points, dist z i.val ≤ 5980*b := by
  have hh : |offset g z| ≤ 51*b := Strong.Taper.soften_bound h.pos hz
  have hl : 0 < depth N c d z := hs.1.trans (lt_min_iff.mp hp).1
  have ha : depth N c d z ≤ 9*b := by
    have hx := (min_le_iff.mp hu).resolve_right (show ¬ buffer g b z ≤ s+8*b by
      unfold buffer
      linarith only [hh,hs.2,h.pos])
    linarith only [hx,hs.2]
  obtain ⟨i,hi⟩ := h.near_mark (hh.trans (by linarith only [h.pos])) hl
    (ha.trans (by linarith only [h.pos]))
  have hc : g.cross.C ≤ 99 := by linarith only [g.slope]
  refine ⟨i,?_⟩
  linarith only [hi,mul_le_mul hc (add_le_add hh ha)
    (add_nonneg (abs_nonneg _) hl.le) (by norm_num),ha,h.pos]

end Wide
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Pivot.Collar
end
