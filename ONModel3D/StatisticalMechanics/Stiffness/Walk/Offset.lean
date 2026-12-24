module

public import ONModel3D.StatisticalMechanics.Stiffness.Walk.Ball
public import ONModel3D.StatisticalMechanics.Stiffness.Frozen.Row
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Tactic.Linarith

/-! The sum over all sites as a sum over the translations of a box. A site is counted
at the shortest translation which reaches it, so the distance to the box is known. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Walk

open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
open QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Geometry (mem_move_box dist_le_iff)
open scoped Classical ENNReal

variable {x y : Site} {n : ℕ}

/-- The shortest translation of the box of radius n which reaches a site. -/
def offset (n : ℕ) (x : Site) : Site := fun i => x i - max (-(n:ℤ)) (min (x i) n)

theorem mem_offset (n : ℕ) (x : Site) : x ∈ move (offset n x) (box n) := by
  refine mem_move_box.mpr fun i => ?_
  simp only [offset, abs_le]
  omega

theorem norm_offset_le (hy : y ∈ box n) : ‖offset n x‖ ≤ dist x y := by
  have h1 := (Pressure.box_mem_iff y n).mp hy
  rw [pi_norm_le_iff_of_nonneg dist_nonneg]
  intro i
  refine le_trans ?_ (dist_le_pi_dist x y i)
  rw [Int.dist_eq, Int.norm_eq_abs]
  have h2 := h1 i
  have h3 : |offset n x i| ≤ |x i - y i| := by
    simp only [offset]
    rcases le_total 0 (x i - y i) with h | h
    · rw [abs_of_nonneg h, abs_le]
      omega
    · rw [abs_of_nonpos h, abs_le]
      omega
  exact_mod_cast h3

/-- The sum over all sites is a sum over the translations of a box. -/
theorem tsum_le_offset (n : ℕ) (F : Site → ℝ≥0∞) : ∑' x, F x ≤
    ∑' k, ∑ x ∈ move k (box n), if offset n x = k then F x else 0 := by
  have h1 (x : Site) : F x = ∑' k, if offset n x = k then F x else 0 := by
    rw [tsum_eq_single (offset n x) fun k hk => ite_eq_right fun h => hk h.symm, ite_eq_left rfl]
  calc ∑' x, F x = ∑' x, ∑' k, (if offset n x = k then F x else 0) := tsum_congr h1
    _ = ∑' k, ∑' x, (if offset n x = k then F x else 0) := tsum_comm
    _ ≤ _ := le_of_eq (tsum_congr fun k => tsum_eq_sum fun x hx =>
        ite_eq_right fun h => hx (h ▸ mem_offset n x))

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Walk
end
