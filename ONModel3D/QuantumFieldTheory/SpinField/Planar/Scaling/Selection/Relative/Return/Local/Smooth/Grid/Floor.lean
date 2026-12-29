module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Smooth.Grid.Stencil
public import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith

/-! A lower grid corner is within one mesh of the real point.
Refining a corner changes its lattice address by bounded digits. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Smooth.Grid

open Filter
open scoped Topology

variable {I : Type}

theorem tendsto_mesh {b : ℕ} (hb : 1 < b) : Tendsto (mesh b) atTop (𝓝 0) := by
  have hb' : (1:ℝ) < b := by exact_mod_cast hb
  change Tendsto (fun k => ((b:ℝ)^k)⁻¹) atTop (𝓝 0)
  simp_rw [← inv_pow]
  exact tendsto_pow_atTop_nhds_zero_of_lt_one
      (inv_nonneg.mpr (zero_le_one.trans hb'.le)) (inv_lt_one_of_one_lt₀ hb')

theorem snap_refine {b : ℕ} (hb : 0 < b) (k : ℕ) (y : I → ℝ) (i : I) :
    0 ≤ (snap b (k+1) y-b • snap b k y) i ∧
      (snap b (k+1) y-b • snap b k y) i < (b:ℤ) := by
  let u := (b:ℝ)^k*y i
  have hb' : 0 < (b:ℝ) := Nat.cast_pos.mpr hb
  have he : (b:ℝ)^(k+1)*y i = (b:ℝ)*u := by rw [pow_succ]; dsimp only [u]; ring
  simp only [snap,Pi.sub_apply,nsmul_eq_mul,he]
  have h₁ : (b:ℤ)*⌊u⌋ ≤ ⌊(b:ℝ)*u⌋ :=
    Int.le_floor.mpr (by
      push_cast
      exact mul_le_mul_of_nonneg_left (Int.floor_le u) hb'.le)
  have h₂ : ⌊(b:ℝ)*u⌋ < (b:ℤ)*(⌊u⌋+1) :=
    Int.floor_lt.mpr (by
      push_cast
      exact mul_lt_mul_of_pos_left (Int.lt_floor_add_one u) hb')
  rw [mul_add,mul_one] at h₂
  change 0 ≤ ⌊(b:ℝ)*u⌋-(b:ℤ)*⌊u⌋ ∧ ⌊(b:ℝ)*u⌋-(b:ℤ)*⌊u⌋ < (b:ℤ)
  omega

variable [Fintype I]

theorem norm_snap_refine_le {b : ℕ} (hb : 0 < b) (k : ℕ) (y : I → ℝ) :
    ‖snap b (k+1) y-b • snap b k y‖ ≤ (b:ℝ) := by
  apply (pi_norm_le_iff_of_nonneg (Nat.cast_nonneg _)).mpr
  intro i
  have hi := snap_refine hb k y i
  have hi₀ : 0 ≤ ((snap b (k+1) y-b • snap b k y) i:ℝ) := by exact_mod_cast hi.1
  rw [Int.norm_eq_abs,abs_of_nonneg hi₀]
  exact_mod_cast hi.2.le

theorem point_snap_dist {b : ℕ} (hb : 0 < b) (k : ℕ) (y : I → ℝ) :
    dist (point b k (snap b k y)) y ≤ mesh b k := by
  let u := (b:ℝ)^k
  have hu : 0 < u := pow_pos (Nat.cast_pos.mpr hb) _
  rw [dist_eq_norm]
  apply (pi_norm_le_iff_of_nonneg (mesh_pos hb k).le).mpr
  intro i
  change |(⌊u*y i⌋:ℝ)/u-y i| ≤ u⁻¹
  rw [abs_le]
  have h₁ : y i-u⁻¹ ≤ (⌊u*y i⌋:ℝ)/u := by
    rw [le_div_iff₀ hu,sub_mul,inv_mul_cancel₀ hu.ne']
    rw [mul_comm (y i) u]
    linarith only [Int.lt_floor_add_one (u*y i)]
  have h₂ : (⌊u*y i⌋:ℝ)/u ≤ y i := by
    rw [div_le_iff₀ hu,mul_comm]
    exact Int.floor_le _
  exact ⟨by linarith only [h₁],(sub_nonpos.mpr h₂).trans (inv_nonneg.mpr hu.le)⟩

theorem point_snap_tendsto {b : ℕ} (hb : 1 < b) (y : I → ℝ) :
    Tendsto (fun k => point b k (snap b k y)) atTop (𝓝 y) := by
  rw [tendsto_iff_dist_tendsto_zero]
  exact squeeze_zero (fun _ => dist_nonneg) (fun k => point_snap_dist (zero_lt_one.trans hb) k y)
    (tendsto_mesh hb)

private theorem norm_cast_site (z : I → ℤ) : ‖fun i => (z i:ℝ)‖ = ‖z‖ := by
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro i
    rw [Int.norm_cast_real]
    exact norm_le_pi_norm z i
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro i
    rw [← Int.norm_cast_real]
    exact norm_le_pi_norm (fun i => (z i:ℝ)) i

theorem point_dist {b : ℕ} (hb : 0 < b) (k : ℕ) (z w : I → ℤ) :
    dist (point b k z) (point b k w) = mesh b k*‖z-w‖ := by
  have he : point b k z-point b k w = mesh b k • (fun i => ((z-w) i:ℝ)) := by
    funext i
    simp only [point,mesh,Pi.sub_apply,Int.cast_sub,Pi.smul_apply,smul_eq_mul,div_eq_mul_inv]
    ring
  rw [dist_eq_norm,he,norm_smul,Real.norm_of_nonneg (mesh_pos hb k).le,norm_cast_site]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Smooth.Grid
end
