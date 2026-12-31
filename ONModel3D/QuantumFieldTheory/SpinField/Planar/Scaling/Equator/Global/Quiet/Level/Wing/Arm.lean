module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Wing.Gap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Pivot.Slice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Restrict both tangent coordinates by advancing cutoffs. At
a fixed end the opposite cutoff is already inactive, and the next
readout satisfies the local hypotheses of the pivot comparison. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Wing

open Real Set Metric Biarc
open Pivot (center)
open Pivot.Tent (window)
open Refined.Cell (Seam rim_union rim_inter)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open scoped RealInnerProductSpace

variable {f k j : Frame} {w a b e a' b' x y u : ℝ} {z : ℂ} {N U : Set ℂ}

structure Arm (f k : Frame) (a b w e : ℝ) (N U : Set ℂ) : Prop where
  frame : End f k a w e
  bend : |b| ≤ 11
  advance : a < b
  outside : U ⊆ f.disk w
  first : ∀ z ∈ f.disk w, w/10^7 < e*coord f (stereo z) →
    (z ∈ N ↔ 0 < k.score a (stereo z))
  last : ∀ z ∈ f.disk w, w/10^7 < e*coord f (stereo z) →
    (z ∈ U ↔ 0 < k.score b (stereo z))

def gate (k : Frame) (x : ℝ) := {z | coord k (stereo z) < x}

def stage (k j : Frame) (x y : ℝ) (N U : Set ℂ) :=
  N ∪ (U ∩ (gate k x ∩ gate j y))

theorem gate_open (k : Frame) (x : ℝ) : IsOpen (gate k x) :=
  isOpen_lt (continuous_const.inner stereo_continuous) continuous_const

theorem stage_open (hn : IsOpen N) (hu : IsOpen U) (k j : Frame) (x y : ℝ) :
    IsOpen (stage k j x y N U) :=
  hn.union (hu.inter ((gate_open _ _).inter (gate_open _ _)))

theorem stage_mono (k j : Frame) (y : ℝ) (N U : Set ℂ) :
    Monotone fun x => stage k j x y N U :=
  fun _ _ h => union_subset_union Subset.rfl (inter_subset_inter_right _
    (inter_subset_inter_left _ (fun _ hz => lt_of_lt_of_le hz h)))

theorem stage_swap (k j : Frame) (x y : ℝ) (N U : Set ℂ) :
    stage k j x y N U = stage j k y x N U := by
  rw [stage,stage,inter_comm (gate k x)]

theorem stage_subset (hi : N ⊆ U) : stage k j x y N U ⊆ U :=
  union_subset hi inter_subset_left

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {ξ : ℝ → H}

local notation "𝓜" => planeNet G.net

theorem gate_rim (m : Seamless 𝓜) (hr : Corner.Rotations G ξ) (k : Frame) (x : ℝ) :
    Seam 𝓜 (frontier (gate k x)) :=
  (spherical m hr (norm_ne_zero_iff.mp (k.norm_tangent.trans_ne one_ne_zero)) x).mono m
    (frontier_lt_subset_eq (continuous_const.inner stereo_continuous) continuous_const)
    isClosed_frontier

theorem stage_rim (m : Seamless 𝓜) (hr : Corner.Rotations G ξ)
    (hn : Seam 𝓜 (frontier N)) (hu : Seam 𝓜 (frontier U)) (k j : Frame) (x y : ℝ) :
    Seam 𝓜 (frontier (stage k j x y N U)) :=
  rim_union m hn (rim_inter m hu (rim_inter m (gate_rim m hr _ _) (gate_rim m hr _ _)))

namespace End

variable (h : End f j a' w (-e))
include h

theorem remote (hz : z ∈ f.disk w) (hh : w/10^7 < e*coord f (stereo z))
    (hy : start w ≤ y) : z ∈ gate j y := by
  have hi := h.project (y := stereo z) (le_of_lt hz)
  change coord j (stereo z) < y
  unfold start at hy
  linarith only [(abs_le.mp hi).2,hh,hy,h.radius.1,
    mul_le_mul_of_nonneg_right h.radius.2 h.radius.1.le]

end End

theorem length_pos (hx : x < 0) : 0 < length x := by exact div_pos (neg_pos.mpr hx) (by norm_num)

theorem full_range (hw : 0 < w) (hx : x ∈ Ico (start w) 0) : x ∈ Ico (-w) 0 := by
  refine ⟨?_,hx.2⟩
  have hh := hx.1
  unfold start at hh
  linarith only [hw,hh]

namespace Arm

variable (h : Arm f k a b w e N U)
include h

theorem window_mem (hx : x ∈ Ico (start w) 0) (hz : z ∈ window k x (length x)) :
    z ∈ f.disk w := h.frame.window_inside (full_range h.frame.radius.1 hx) hz

theorem filled (hx : x ∈ Ico (start w) 0) (hy : start w ≤ y)
    (hj : End f j a' w (-e)) (hz : z ∈ window k x (length x)) :
    z ∈ stage k j u y N U ↔
      0 < k.score a (stereo z) ∨ (0 < k.score b (stereo z) ∧ coord k (stereo z) < u) := by
  have hd := h.window_mem hx hz
  have ht := h.frame.exposure hx hz
  rw [stage,mem_union,mem_inter_iff,mem_inter_iff,and_iff_left (hj.remote hd ht hy),
    h.first z hd ht,h.last z hd ht]
  rfl

theorem slice (hx : x ∈ Ico (start w) 0) (hy : start w ≤ y)
    (hj : End f j a' w (-e)) (hu : u ≤ x+length x/50000) :
    Pivot.Tent.Slice k b a x (length x) (stage k j x y N U) (stage k j u y N U) := by
  have hh := length_pos hx.2
  constructor
  · exact fun z hz he => (h.filled hx hy hj hz).mpr (.inl he)
  · exact fun z hz ht he => (h.filled hx hy hj hz).mpr (.inr ⟨he,ht⟩)
  · intro z hz hd _
    exact ((h.filled hx hy hj hd).mp hz).elim (fun he =>
      he.trans_le (Pivot.Tent.score_order _ h.advance.le (stereo_unit z))) And.left
  · intro z hz hd ht
    exact ((h.filled hx hy hj hd).mp hz).resolve_right fun he => he.2.not_ge (hu.trans ht)
  intro z hz hd
  have hi : ‖stereo z-k.base‖ ≤ 10^9*length x := by
    refine (norm_sub_le_norm_sub_add_norm_sub _ (Pivot.center k x) _).trans ?_
    rw [Pivot.center_base,abs_of_neg hx.2]
    change ‖stereo z-Pivot.center k x‖ < 2*length x at hd
    unfold length at *
    linarith only [hd,hx.2]
  rcases (h.filled hx hy hj hd).mp hz with he|he
  · exact (neg_nonpos.mpr (by positivity)).trans he.le
  have hu' := he.1
  rw [k.score_chord b (stereo_unit z)] at hu'
  rw [k.score_chord a (stereo_unit z)]
  linarith only [hu',pow_le_pow_left₀ (norm_nonneg _) hi 2,
    mul_le_mul_of_nonneg_right (abs_le.mp h.frame.bend).1 (sq_nonneg ‖stereo z-k.base‖),
    mul_le_mul_of_nonneg_right (abs_le.mp h.bend).2 (sq_nonneg ‖stereo z-k.base‖),
    sq_nonneg (length x)]

end Arm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Wing
end
