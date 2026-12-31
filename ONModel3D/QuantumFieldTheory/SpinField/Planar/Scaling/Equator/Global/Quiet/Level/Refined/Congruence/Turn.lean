module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Congruence.Ruler
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Congruence.Base
import Mathlib.Tactic.Linarith

/-! Rotations about the vertical axis preserve the base disk.
In the rotated grid only the centres of the pencils move. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Congruence

open Set Metric
open Refined.Cell (envelope)
open Refined.Latitude (belt widths)

variable {θ r u : ℝ}

theorem normal_turn (k : ℝ) (hk : 0 < k) (w : Circle) :
    normal k (fun z => (w:ℂ)*z) = ⇑(rotation w) := by
  funext z
  have he : rotation w (k • z) = k • rotation w z := map_smul _ _ _
  rw [normal,← rotation_apply,he,inv_smul_smul₀ hk.ne']

theorem turn_chart (w : Circle) : OpenChart (rotation w) := by
  refine ⟨(rotation w).injective.injOn,fun A _ ho => (rotation w).toHomeomorph.isOpenMap A ho,
    fun A _ => ?_⟩
  exact ((rotation w).toHomeomorph.image_closure A).symm

theorem turn_rule (hu : u ∈ Ioo (1:ℝ) 2) (w : Circle) :
    ∃ F, Ruler (envelope u) (rotation w) F := by
  let q := rotation w
  have hm : Coordinate (envelope u) q := by
    refine ⟨fun z hz => ?_,fun z _ v _ => ?_,fun z _ v _ => ?_⟩
    · rw [q.norm_map]
      exact (native hu).room z hz
    all_goals rw [q.dist_map]; exact le_mul_of_one_le_left dist_nonneg (by norm_num)
  let F : Pencil := fun c r => (q.symm c,r)
  refine ⟨F,hm,?_,?_,?_,?_,?_⟩
  · intro c _ r _
    change _ ∩ (q ⁻¹' ball c r) = _ ∩ ball (q.symm c) r
    congr 1
    ext z
    rw [mem_preimage,mem_ball,mem_ball,← q.dist_map z (q.symm c),q.apply_symm_apply]
  · intro c hc r hr
    change ‖q.symm c‖ ≤ 24 ∧ r ≤ 24
    rw [q.symm.norm_map]
    exact ⟨(Section.axis_norm hc).trans (by norm_num),hr.2.trans (by norm_num)⟩
  · intro c _ r hr
    change r ≤ 2*r
    linarith only [hr.1]
  · intro c hc d hd hn r _ t _
    rw [Prod.dist_eq]
    apply le_max_of_le_left
    change 1 ≤ dist (q.symm c) (q.symm d)
    rw [q.symm.dist_map]
    exact Dyadic.axis_separated hc hd hn
  intro c _ r _ t _
  rw [Prod.dist_eq]
  change |r-t| ≤ 2*max _ (dist r t)
  rw [Real.dist_eq]
  linarith only [le_max_right (dist (q.symm c) (q.symm c)) |r-t|,abs_nonneg (r-t)]

theorem turn_pattern (θ r : ℝ) (w : Circle) : rotation w '' pattern θ r = pattern θ r := by
  ext z
  constructor
  · rintro ⟨x,hx,rfl⟩
    rw [pattern,mem_ball_zero_iff,(rotation w).norm_map]
    exact mem_ball_zero_iff.mp hx
  intro hz
  refine ⟨(rotation w).symm z,?_,(rotation w).apply_symm_apply z⟩
  rw [pattern,mem_ball_zero_iff,(rotation w).symm.norm_map]
  exact mem_ball_zero_iff.mp hz

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Congruence
