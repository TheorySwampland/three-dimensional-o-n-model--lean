module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Stair.Unit
import Mathlib.Tactic.FieldSimp

/-! The physical position of any microscopic site differs from
the sampling position of its fine block by at most one coarse
mesh width, uniformly in the microscopic radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match.Stair

open Filter QFTInfra.Foundation Critical
open Stress.Fixed.Construction.Mesh.Root (embed)
open Stress.Fixed.Construction.Mesh.Height (embed_norm)
open Stress.Fixed.Construction.Mesh.Root.Block
open Band.Tree (combine width_combine index_iff)

def point (l : ℕ) (x : Site) : Point 2 := (width l:ℝ)⁻¹ • embed x

theorem norm_point (l : ℕ) (x : Site) : ‖point l x‖ = ‖x‖/(width l:ℝ) := by
  rw [point,norm_smul,embed_norm,Real.norm_of_nonneg (by positivity),div_eq_inv_mul]

theorem point_mem {l : ℕ} {x : Site} (hx : x ∈ box l) :
    point l x ∈ Metric.closedBall 0 1 := by
  rw [Metric.mem_closedBall,dist_zero_right,norm_point,div_le_iff₀ (Nat.cast_pos.mpr
    (width_pos _)),one_mul]
  exact (mem_box_norm.mp hx).trans (Nat.cast_le.mpr (by unfold width; omega))

theorem center_point (m l : ℕ) (k : Site) :
    point (combine m l) (width l • k) = point m k := by
  have h : 0 < (width l : ℝ) := Nat.cast_pos.mpr (width_pos _)
  rw [point,point,width_combine,Nat.cast_mul,map_nsmul,
    ← Nat.cast_smul_eq_nsmul ℝ,smul_smul]
  congr 1
  field_simp

theorem dist_le (m l : ℕ) (x : Site) :
    dist (point m (index 0 l x)) (point (combine m l) x) ≤ 1/(width m:ℝ) := by
  have h := index_mem 0 l x
  rw [tile,mem_move_box,center,zero_add] at h
  have h₁ : 0 < (width l:ℝ) := Nat.cast_pos.mpr (width_pos _)
  have h₂ : 0 < (width m:ℝ) := Nat.cast_pos.mpr (width_pos _)
  rw [← center_point m l,dist_comm,dist_eq_norm,point,point,← smul_sub,← map_sub,
    norm_smul,embed_norm,width_combine,Nat.cast_mul,Real.norm_of_nonneg (by positivity),
    ← div_eq_inv_mul]
  refine (div_le_div_of_nonneg_right h (by positivity)).trans ?_
  have hl : (l:ℝ) ≤ width l := Nat.cast_le.mpr (by unfold width; omega)
  field_simp
  exact hl

theorem approximate (f : RealTest) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ l : ℕ, ∀ x ∈ box (combine m l),
      |f (point m (index 0 l x)) - f (point (combine m l) x)| ≤ ε := by
  have h := (isCompact_closedBall (0:Point 2) 1).uniformContinuousOn_of_continuous
    f.continuous.continuousOn
  obtain ⟨d,hd,hu⟩ := Metric.uniformContinuousOn_iff.mp h ε he
  have hw : Tendsto width atTop atTop :=
    tendsto_atTop_mono (fun m => show id m ≤ width m by unfold id width; omega) tendsto_id
  filter_upwards [(tendsto_natCast_atTop_atTop.comp hw).eventually_gt_atTop (1/d)]
    with m hm l x hx
  have ht : 1/(width m:ℝ) < d := by
    rw [div_lt_iff₀ (Nat.cast_pos.mpr (width_pos _)),mul_comm]
    exact (div_lt_iff₀ hd).mp hm
  have hi := index_iff.mpr hx
  rw [← Real.dist_eq]
  exact (hu _ (point_mem hi) _ (point_mem hx) ((dist_le m l x).trans_lt ht)).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match.Stair
end
