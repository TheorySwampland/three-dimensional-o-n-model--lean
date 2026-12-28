module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Block.Geometry

/-! A coarse box is exactly the union of its constituent tiles,
including all sites of the outermost layer. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root

open MeasureTheory QFTInfra.Foundation StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin

open StatisticalMechanics

namespace Block

variable {c x v : Site} {L m : ℕ}

theorem mem_ball : x ∈ ball c L v m ↔ index c L x ∈ move v (box m) := by
  let i := index c L x
  have hi := tile_dist (index_mem c L x)
  have hw : (width L : ℝ) = 2 * L + 1 := by simp [width]
  have hp : 0 ≤ (width L : ℝ) := Nat.cast_nonneg _
  rw [ball,mem_move_box,mem_move_box,Nat.cast_add,Nat.cast_mul,← dist_eq_norm]
  constructor
  · intro hx
    apply norm_discrete
    apply lt_of_mul_lt_mul_left _ hp
    have he := dist_triangle (center c L i) x (center c L v)
    rw [center_dist,dist_comm (center c L i)] at he
    change (width L : ℝ) * ‖i - v‖ < _
    change dist x (center c L i) ≤ (L : ℝ) at hi
    linarith only [hw,hx,hi,he]
  · intro hx
    refine (dist_triangle x (center c L i) (center c L v)).trans ?_
    rw [center_dist,add_comm]
    exact add_le_add ((mul_le_mul_of_nonneg_left hx hp).trans_eq (mul_comm ..)) hi

theorem ball_eq (c : Site) (L : ℕ) (v : Site) (m : ℕ) :
    ball c L v m = (move v (box m)).biUnion (tile c L) := by
  ext x
  rw [mem_ball,Finset.mem_biUnion]
  exact ⟨fun hx => ⟨_,hx,index_mem c L x⟩,by
    rintro ⟨i,hi,hx⟩
    exact (mem_tile.mp hx).symm ▸ hi⟩

end Block

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root
end
