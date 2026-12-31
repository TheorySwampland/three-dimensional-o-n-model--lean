module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Pencil.Floor
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Boundaries formed by intersections and unions inherit a single finite circle cover. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Pencil

open Real Set Metric Biarc Filter
open Latitude (widths belt)
open scoped Pointwise RealInnerProductSpace Topology

variable {a r u θ s b v d : ℝ} {w z : ℂ} {x : Space}

open scoped Classical

def Marked (K : Finset (ℂ × ℝ)) (U : Set ℂ) :=
  IsOpen U ∧ frontier U ⊆ ⋃ i ∈ K, sphere i.1 i.2

structure Covers (K : Finset (ℂ × ℝ)) (a : ℝ) : Prop where
  count : K.card ≤ 3
  bound : ∀ i ∈ K, ‖i.1‖ ≤ 100 ∧ a^3 ≤ i.2 ∧ i.2 ≤ 3 ∧ 1 ≤ 100*i.2
  apart : ∀ i ∈ K, ∀ j ∈ K, i ≠ j → a^3 ≤ dist i j

variable {K : Finset (ℂ × ℝ)} {D E : Set ℂ} {m : ℝ}

theorem Marked.union (hd : Marked K D) (he : Marked K E) : Marked K (D ∪ E) :=
  ⟨hd.1.union he.1,(frontier_union_subset ..).trans
    (union_subset (inter_subset_left.trans hd.2) (inter_subset_right.trans he.2))⟩

theorem Marked.inter (hd : Marked K D) (he : Marked K E) : Marked K (D ∩ E) :=
  ⟨hd.1.inter he.1,(frontier_inter_subset ..).trans
    (union_subset (inter_subset_left.trans hd.2) (inter_subset_right.trans he.2))⟩

theorem Marked.rim (hd : Marked K D) (h : Covers K a) : Terminal.Rim 3 100 a D :=
  ⟨hd.1,K,h.count,hd.2,fun i hi =>
    let ⟨hx,hy,hz,hu⟩ := h.bound i hi
    ⟨hx,hy,hz,.inr hu⟩,h.apart⟩

def label (m : ℝ) (x : ℂ) (u : ℝ) := (m⁻¹ • x, m⁻¹*u)

theorem mark_ball (hm : 0 < m) (hi : label m z u ∈ K) :
    Marked K (m⁻¹ • ball z u) := by
  rw [smul_ball (inv_ne_zero hm.ne'),Real.norm_of_nonneg (by positivity)]
  exact ⟨isOpen_ball,fun _ hz => mem_iUnion₂.mpr ⟨_,hi,frontier_ball_subset_sphere hz⟩⟩

theorem label_bounds (ha : Small a) (hm : m ∈ Icc (21/10) (24/10))
    (hz : ‖z‖ ≤ 5) (hu : u ∈ Icc (44/100) 5) :
    let i := label m z u
    ‖i.1‖ ≤ 100 ∧ a^3 ≤ i.2 ∧ i.2 ≤ 3 ∧ 1 ≤ 100*i.2 := by
  have hp : 0 < m := lt_of_lt_of_le (by norm_num) hm.1
  dsimp only [label]
  rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_le_iff₀ hp,
    le_inv_mul_iff₀ hp,inv_mul_le_iff₀ hp,← mul_assoc 100,mul_comm 100,
    mul_assoc,le_inv_mul_iff₀ hp]
  have hx := pow_le_pow_left₀ ha.1.le ha.2 3
  refine ⟨?_,?_,?_,?_⟩ <;> linarith only [hm.1,hm.2,hu.1,hu.2,hz,
    mul_le_mul hm.2 hx (pow_pos ha.1 3).le (by norm_num)]

theorem label_gap (ha : Small a) (hm : m ∈ Icc (21/10) (24/10))
    (hz : 1/100 ≤ dist w z) (u v : ℝ) :
    a^3 ≤ dist (label m w u) (label m z v) := by
  have hp : 0 < m := lt_of_lt_of_le (by norm_num) hm.1
  rw [Prod.dist_eq]
  apply le_max_of_le_left
  dsimp only [label]
  rw [dist_smul₀,Real.norm_of_nonneg (by positivity),le_inv_mul_iff₀ hp]
  linarith only [hz,mul_le_mul hm.2 (pow_le_pow_left₀ ha.1.le ha.2 3)
    (pow_pos ha.1 3).le (by norm_num)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Pencil
end
