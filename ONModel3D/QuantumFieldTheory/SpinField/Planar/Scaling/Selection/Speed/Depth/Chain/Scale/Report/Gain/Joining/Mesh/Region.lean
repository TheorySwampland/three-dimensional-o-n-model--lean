module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Division.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Pack.Grid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Restart.Tile
import Mathlib.Tactic.Positivity

/-! Rescale the full probe grid into a finite cube containing the
target support. The bounding cube has an exact integer width ratio. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Mesh

open Finset MeasureTheory Critical StatisticalMechanics Filter
open QFTInfra.Foundation (Point)
open Recovery.Layer.Band.Tree (combine width_combine)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Stress.Fixed.Construction.Mesh.Height (embed_norm)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Division (center)
open scoped Classical Topology

variable {f : RealTest} {M n : ℕ} {i : Site}

theorem mesh_pos (n : ℕ) : 0 < (width n:ℝ) := Nat.cast_pos.mpr (width_pos n)

theorem mesh_limit : Tendsto (fun n => (width n:ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (fun n => show id n ≤ width n by
    unfold id width; omega) tendsto_id)

def sites (M n : ℕ) (f : RealTest) :=
  (box (combine M n)).filter fun i => center n i ∈ tsupport ⇑f

theorem selected (hi : i ∈ sites M n f) : center n i ∈ tsupport ⇑f := (mem_filter.mp hi).2

theorem grows (M : ℕ) : Tendsto (fun n => (width (combine M n):ℝ)) atTop atTop := by
  simp_rw [width_combine,Nat.cast_mul]
  exact mesh_limit.atTop_mul_const (mesh_pos M)

theorem bounded (hf : HasCompactSupport ⇑f) : ∃ M : ℕ, ∀ x ∈ tsupport ⇑f, ‖x‖ ≤ (M:ℝ) := by
  obtain ⟨C,hC⟩ := hf.isCompact.isBounded.exists_norm_le
  obtain ⟨M,hM⟩ := exists_nat_gt C
  exact ⟨M,fun x hx => (hC x hx).trans hM.le⟩

theorem included (h : ‖center n i‖ ≤ (M:ℝ)) : i ∈ box (combine M n) := by
  rw [center,norm_smul,embed_norm,Real.norm_of_nonneg (inv_pos.mpr (mesh_pos n)).le,
    inv_mul_le_iff₀ (mesh_pos n)] at h
  rw [mem_box_norm,combine,Nat.cast_add,Nat.cast_mul,mul_comm (M:ℝ)]
  exact h.trans (le_add_of_nonneg_right (Nat.cast_nonneg _))

theorem outside (hf : ∀ x ∈ tsupport ⇑f, ‖x‖ ≤ (M:ℝ)) (hi : i ∉ sites M n f) :
    f (center n i) = 0 := by
  by_contra h
  have hx := subset_tsupport ⇑f (show center n i ∈ Function.support ⇑f from h)
  exact hi (mem_filter.mpr ⟨included (hf _ hx),hx⟩)

open Scaling.Equator.Window.Prediction (gap_cast)

theorem away {i j : Site} (h : i ≠ j) : 1 ≤ dist (embed i) (embed j) := by
  rw [dist_eq_norm,← map_sub,embed_norm,← dist_eq_norm]
  have he : 0 < (Scaling.Equator.Window.Prediction.gap j i : ℝ) := by rw [gap_cast]; exact dist_pos.mpr h
  have hv : 1 ≤ Scaling.Equator.Window.Prediction.gap j i := Nat.cast_pos.mp he
  rw [← gap_cast]
  exact_mod_cast hv

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Mesh
end
