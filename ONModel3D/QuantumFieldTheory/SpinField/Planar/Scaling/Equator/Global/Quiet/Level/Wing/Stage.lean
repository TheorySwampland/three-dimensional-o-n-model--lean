module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Wing.Arm
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Pivot.Readout
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Localize the entire new increment in a single window. At
zero cutoff the advancing condition recovers the whole chamber,
including the two vanishing tips. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Wing

open Real Set Metric Biarc
open Pivot.Tent (window)
open scoped RealInnerProductSpace

variable {f k j : Frame} {w a b e a' b' x y u : ℝ} {z : ℂ} {N U : Set ℂ}

namespace Arm

variable (h : Arm f k a b w e N U)
include h

theorem beyond (hz : z ∈ U) (ht : start w ≤ coord k (stereo z)) :
    w/10^7 < e*coord f (stereo z) := by
  have hh := h.frame.project (y := stereo z) (le_of_lt (h.outside hz))
  unfold start at ht
  linarith only [ht,(abs_le.mp hh).2,h.frame.radius.1,
    mul_le_mul_of_nonneg_right h.frame.radius.2 h.frame.radius.1.le]

theorem gap (hz : z ∈ U) (hn : z ∉ N) (ht : start w ≤ coord k (stereo z)) :
    between k a b (stereo z) := by
  have hd := h.outside hz
  have hh := h.beyond hz ht
  exact ⟨le_of_not_gt (fun hu => hn ((h.first z hd hh).mpr hu)),(h.last z hd hh).mp hz⟩

theorem negative (hz : z ∈ U) (hn : z ∉ N) : coord k (stereo z) < 0 := by
  by_cases ht : start w ≤ coord k (stereo z)
  · exact h.frame.sign_inside h.bend (stereo_unit z) (h.outside hz) (h.gap hz hn ht)
  unfold start at ht
  linarith only [le_of_not_ge ht,h.frame.radius.1]

theorem finished (hj : Arm f j a' b' w (-e) N U) (hi : N ⊆ U) :
    stage k j 0 0 N U = U := by
  refine Subset.antisymm (stage_subset hi) ?_
  intro z hz
  by_cases hn : z ∈ N
  · exact .inl hn
  exact .inr ⟨hz,h.negative hz hn,hj.negative hz hn⟩

theorem local_length (hx : x ∈ Ico (start w) 0) : length x ∈ Ioc (0:ℝ) (1/10^80) := by
  refine ⟨length_pos hx.2,?_⟩
  unfold length
  linarith only [(full_range h.frame.radius.1 hx).1,h.frame.radius.2]

theorem added (hx : x ∈ Ico (start w) 0) (hu : u ≤ x+length x/50000) :
    stage k j u y N U \ closure (stage k j x y N U) ⊆ window k x (length x) := by
  intro z hz
  have hn : z ∉ N := fun hi => hz.2 (subset_closure (.inl hi))
  obtain ⟨hv,ht,hy⟩ := hz.1.resolve_left hn
  have hi : x ≤ coord k (stereo z) :=
    le_of_not_gt fun hh => hz.2 (subset_closure (.inr ⟨hv,hh,hy⟩))
  have hg := h.gap hv hn (hx.1.trans hi)
  have hb := h.frame.bend.trans (by norm_num : (10:ℝ) ≤ 11)
  have hd := (h.frame.near (y := stereo z) (le_of_lt (h.outside hv))).trans
    (by linarith only [h.frame.radius.2] : 2*w ≤ 1/100)
  have hc := band_chord hb h.bend (stereo_unit z) hd hg
  rw [abs_of_neg (h.negative hv hn)] at hc
  have hp := h.local_length hx
  have he : ‖stereo z-k.base‖ ≤ 3*10^8*length x := by
    unfold length
    linarith only [hi,hc]
  change ‖stereo z-Pivot.center k x‖ < 2*length x
  refine (band_center hb h.bend (stereo_unit z) hg).trans_lt ?_
  rw [abs_of_nonneg (sub_nonneg.mpr hi)]
  change coord k (stereo z) < u at ht
  linarith only [ht,hu,pow_le_pow_left₀ (norm_nonneg _) he 2,
    mul_le_mul_of_nonneg_right hp.2 hp.1.le,hp.1]

theorem local_data (hx : x ∈ Ico (start w) 0) (hf : f.base = north)
    (hg : f.normal = triple 0 1 0) (ha : a ≠ 0) (hb : b ≠ 0) :
    Pivot.Tent.Data k b a x (length x) := by
  refine ⟨h.local_length hx,?_,h.bend,h.frame.bend.trans (by norm_num),h.advance,hb,ha,?_,?_⟩
  · rw [abs_of_neg hx.2,length]
    linarith only
  · rw [← hf,h.frame.distance]
    linarith only [h.frame.radius.2]
  rw [← hg]
  linarith only [h.frame.normal,h.frame.radius.2]

end Arm

theorem stage_union {p : ℕ → ℝ} (hp : ∀ n, p n ≤ 0)
    (he : ∀ y : ℝ, y < 0 → ∃ n, y < p n) :
    ⋃ n, stage k j (p n) y N U = stage k j 0 y N U := by
  refine Subset.antisymm (iUnion_subset fun n => stage_mono _ _ _ _ _ (hp n)) ?_
  intro z hz
  rcases hz with hn|⟨hu,hx,hy⟩
  · exact mem_iUnion.mpr ⟨0,.inl hn⟩
  obtain ⟨n,hn⟩ := he _ hx
  exact mem_iUnion.mpr ⟨n,.inr ⟨hu,hn,hy⟩⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Wing
end
