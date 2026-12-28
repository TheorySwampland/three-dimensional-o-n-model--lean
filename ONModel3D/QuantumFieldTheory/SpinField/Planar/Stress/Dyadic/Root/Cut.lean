module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Flip

/-! The single common cutoff on physical positions and its finite
description by occupied cells. The two grids can have different spacings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root

open MeasureTheory QFTInfra.Foundation StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin

namespace Nets

variable (N : Nets)

/-- The same lattice radius for both nets. -/
def reach : ℕ := ⌈102 * N.width⌉₊

/-- Cutoff in units of the root's net spacing. -/
def depth (b : Bool) : ℝ := N.width / N.length b

theorem depth_one (b : Bool) : 1 ≤ N.depth b :=
  (one_le_div (N.length_pos b)).mpr (N.covers b)

theorem reach_eq (b : Bool) : Grid.Net.reach (N.length b) (N.depth b) = N.reach := by
  rw [Grid.Net.reach, reach, depth, mul_assoc,
    mul_div_cancel₀ _ (N.length_pos b).ne']

theorem point_anchor (ω : Sample) (i : Label) :
    ‖N.point ω i - embed (N.anchor ω i)‖ ≤ 1 := by
  have hx := phase_mem (N.point ω i)
  have he := norm_offset_le (phase (N.point ω i))
  rw [offset,Set.indicator_of_mem hx] at he
  exact he

theorem near {ω : Sample} {i j : Label}
    (h : radius (N.point ω j - N.point ω i) ≤ 100 * N.width) :
    N.anchor ω j - N.anchor ω i ∈ box N.reach := by
  rw [Critical.mem_box_norm]
  refine le_trans ?_ (Nat.le_ceil _)
  have hb := (Scaling.Collision.norm_le_radius _).trans h
  have he : ‖embed (N.anchor ω j - N.anchor ω i)‖ = ‖N.anchor ω j - N.anchor ω i‖ :=
    Grid.norm_embed _
  rw [← he, map_sub, ← dist_eq_norm]
  refine (dist_triangle _ (N.point ω j) _).trans ?_
  rw [dist_comm _ (N.point ω j)]
  have ht := dist_triangle (N.point ω j) (N.point ω i) (embed (N.anchor ω i))
  simp only [dist_eq_norm] at ht ⊢
  linarith [N.point_anchor ω j,N.point_anchor ω i,N.width_four]

/-- Euclidean clipping at the common width, in a finite set of cells. -/
def cut (ω : Sample) (i : Label) : Finset Label :=
  ((box N.reach).biUnion fun u => N.labels ω (N.anchor ω i + u)).filter fun j =>
    radius (N.point ω j - N.point ω i) ≤ 100 * N.width

theorem mem_cut {ω : Sample} {i j : Label} :
    j ∈ N.cut ω i ↔ radius (N.point ω j - N.point ω i) ≤ 100 * N.width := by
  rw [cut,Finset.mem_filter]
  exact and_iff_right_of_imp fun h => Finset.mem_biUnion.mpr
    ⟨_,N.near h, (N.mem_labels _ _ _).mpr (by abel)⟩

theorem cut_self (ω : Sample) (i : Label) : i ∈ N.cut ω i := by
  rw [mem_cut,sub_self]
  rw [show radius (0 : Point 2) = 0 by simp [radius]]
  linarith [N.width_four]

theorem cut_move (u : Site) (ω : Sample) (i : Label) :
    N.cut (N.move u ω) (N.perm u ω i) = (N.cut ω i).map (N.perm u ω).toEmbedding := by
  ext j
  obtain ⟨k,rfl⟩ := (N.perm u ω).surjective j
  refine Iff.trans ?_ (Finset.mem_map' (N.perm u ω).toEmbedding (a := k)).symm
  rw [mem_cut,mem_cut,point_move,point_move,sub_sub_sub_cancel_right]

theorem cut_flip (ω : Sample) (i : Label) :
    N.cut (flip ω) (reverse i) = (N.cut ω i).map reverse.toEmbedding := by
  ext j
  obtain ⟨k,rfl⟩ := reverse.surjective j
  refine Iff.trans ?_ (Finset.mem_map' reverse.toEmbedding (a := k)).symm
  rw [mem_cut,mem_cut,point_flip,point_flip,neg_sub_neg,← neg_sub,Geometry.radius_neg]

theorem measurableSet_cut (i j : Label) : MeasurableSet {ω | j ∈ N.cut ω i} := by
  simp only [mem_cut]
  exact measurableSet_le (Geometry.continuous_radius.measurable.comp
    ((N.measurable_point j).sub (N.measurable_point i))) measurable_const

end Nets

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root
end
