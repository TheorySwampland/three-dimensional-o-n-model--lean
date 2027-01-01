module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Grid.Domain
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Joint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! An odd dilation preserves exact interfaces at half-integer
radii. The selected lattice shells therefore exhaust the grid. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Grid

open MeasureTheory Filter Set Critical
open QFTInfra.Foundation (Point)
open Stress.Fixed.Construction.Mesh.Root
open Stress.Fixed.Construction.Mesh.Height (embed_norm)
open scoped Topology Classical

variable {m n B : ℕ} {R v : ℝ} {D : Finset Site} {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]

def edge (m : ℕ) := (m:ℝ) + 1/2

theorem edge_pos (m : ℕ) : 0 < edge m := by unfold edge; positivity

def level (B m n : ℕ) := ((2*m+1)*B^n)/2

theorem level_eq (hB : Odd B) (m n : ℕ) :
    edge (level B m n) = edge m * (B:ℝ)^n := by
  have hh : Odd ((2*m+1)*B^n) := (show Odd (2*m+1) from ⟨m,rfl⟩).mul hB.pow
  obtain ⟨k,hk⟩ := hh
  have he : level B m n = k := by unfold level; omega
  have hr : ((2:ℝ)*m+1)*(B:ℝ)^n = 2*k+1 := by exact_mod_cast hk
  rw [he,edge,edge]
  linarith only [hr]

theorem levels (m : ℕ) (hB : Odd B) (hb : 1 < B) :
    Tendsto (fun n => box (level B m n)) atTop atTop := by
  refine box_tendsto.comp (tendsto_atTop.2 fun l => ?_)
  have h := tendsto_pow_atTop_atTop_of_one_lt (Nat.one_lt_cast.mpr hb : (1:ℝ) < B)
  filter_upwards [h.eventually (eventually_ge_atTop (edge l / edge m))] with n hn
  have he := (div_le_iff₀' (edge_pos _)).mp hn
  rw [← level_eq hB] at he
  rw [edge,edge] at he
  exact_mod_cast (show (l:ℝ) ≤ level B m n by linarith only [he])

theorem nearest_estimate (x : Point 2) : ‖x - embed (nearest x)‖ ≤ 1/2 := by
  have h := mem_cell.mp (phase_mem x)
  exact (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)).mpr fun j => by
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨by rw [← neg_div]; exact (h j).1,(h j).2.le⟩

theorem rounded {i : Site} (hi : ‖i‖ < (m:ℝ)+1) : i ∈ box m := by
  refine mem_box_norm.mpr ((pi_norm_le_iff_of_nonneg (Nat.cast_nonneg _)).mpr fun j => ?_)
  have h := (norm_le_pi_norm i j).trans_lt hi
  rw [Int.norm_eq_abs,← Int.cast_abs] at h ⊢
  have hj : |i j| < (m:ℤ)+1 := by exact_mod_cast h
  exact_mod_cast (show |i j| ≤ (m:ℤ) by omega)

theorem nearest_in {x : Point 2} (hx : x ∈ cube (edge m)) :
    nearest x ∈ box m := by
  refine rounded ?_
  rw [← embed_norm]
  have h := nearest_estimate x
  rw [norm_sub_rev] at h
  have he := mem_cube.mp hx
  unfold edge at he
  exact (norm_le_norm_sub_add _ x).trans_lt (by linarith only [h,he])

theorem near {x : Point 2} (hx : nearest x ∈ box m) : ‖x‖ ≤ edge m := by
  have he := mem_box_norm.mp hx
  rw [← embed_norm] at he
  refine (norm_le_norm_sub_add x (embed (nearest x))).trans ?_
  unfold edge
  linarith only [he,nearest_estimate x]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Grid
end
