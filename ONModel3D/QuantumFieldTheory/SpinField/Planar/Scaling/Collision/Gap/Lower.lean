module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Gap.Retain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Gap.Patch
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Gap.Geometry

/-! The test patch stays at a fixed fraction of the short distance.
The response has a linear term bounded below by the two-cluster
deficit. Its cost has the square of the dose. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Gap

open Filter NonGaussian QFTInfra.Foundation
open Cloud (Stage cluster cluster_le spot atom)
open Collision.Ring (factor factor_pos)
open Harmonic.Spatial (point)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ : ℝ}
  {v y : Point 2} {u α M t b : ℝ}

theorem Setting.field_nonneg (hs : Setting y v u α) (h : Input ν S z μ Δ)
    (hg : GridLimit ν z (powerKernel Δ)) : 0 ≤ field ν z v y :=
  ge_of_tendsto (hs.tendsto_deficit h hg) (Eventually.of_forall fun _ =>
    deficit_nonneg h.free _ _ (Cloud.cube_prob ..).1 (Cloud.cube_prob ..).1
      (Cloud.cube_prob ..).1 (Cloud.cube_prob ..).1)

theorem Setting.price (hs : Setting y v u α) (h : Input ν S z μ Δ)
    (hg : GridLimit ν z (powerKernel Δ)) (hu : UnitCovariance μ Δ)
    (hc : Ring.Capacity ν z Δ 256 M) (ht : 0 < t) (hsmall : M * t ≤ 1/8)
    (hb : b < 2) (hp : ∀ w ∈ (patch Δ v u α).region,
      Cloud.Estimate ν z [0,0] [v,w] (b * powerKernel Δ 0 v ^ 2)
        ((2-b)/96 * factor Δ u ^ 2) ∧
      |powerKernel Δ 0 w - powerKernel Δ 0 v| ≤ (2-b)/96 * factor Δ u) :
    t * ((2-b)/32) * factor Δ u ^ 2 ≤
      512 * α⁻¹^2 * factor Δ u * field ν z v y +
        (256 * penalty M * (α⁻¹^2)^2 + 512) * t^2 * factor Δ u ^ 2 := by
  obtain ⟨i,w,hw,hi,he⟩ := hs.retained h hg hc ht hsmall
  obtain ⟨hvw,h₀w,hwy⟩ := hs.bare h.lower h.upper hw
  have hv : v ≠ w := dist_pos.mp ((half_pos hs.mul_pos).trans_le (hs.dist_v hw).1)
  have hy : y ≠ w := (dist_pos.mp ((by norm_num : (0:ℝ) < 1/2).trans_le (hs.dist_y hw).1)).symm
  have h₀ : 0 ≠ w := (norm_pos_iff.mp ((half_pos hs.pos).trans_le (hs.norm_w hw).1)).symm
  have hε : 0 ≤ (2-b)/96 * factor Δ u ^ 2 := mul_nonneg
    (div_nonneg (sub_nonneg.mpr hb.le) (by norm_num)) (sq_nonneg _)
  obtain ⟨m,hm,hD⟩ := hs.moving_patch h hg hu hi hw (hp w hw).1 hε
  have hwv := moving_pair h hg hu hi hv
  have hwy' := moving_pair h hg hu hi hy
  have hxw := moving_pair h hg hu hi h₀
  rw [← Cloud.joint_pair h hg hu hy,
    Cloud.joint_comm h.toRegular hg (by simp [List.Disjoint,hy]),
    Cloud.joint_pair h hg hu hy.symm] at hwy'
  have hc' : ContinuousAt (powerKernel Δ v) w :=
    (radius_continuous.comp (continuous_const.sub continuous_id)).continuousAt.rpow_const
      (.inl (radius_pos (sub_ne_zero.mpr hv)).ne')
  have hk := hc'.tendsto.comp hi
  have hd := hs.tendsto_deficit h hg
  have hineq := le_of_tendsto_of_tendsto ((hD.const_mul t).mul hwy')
    (((hk.mul (hd.add_const (penalty M * t^2 * factor Δ (α*u)))).add (hd.mul hwv)).add
      (((hxw.pow 2).const_mul (2*t^2)).mul hwy')) he
  have hf := factor_pos Δ hs.pos
  have hq := hs.power_v h.lower h.upper
  have hm' := contrast hf hb hq.1 hq.2 (hp w hw).2 hm
  refine lower hf ht hwy.1 h₀w.1.le h₀w.2 hvw.1.le hvw.2 (hs.scaled h.lower h.upper)
    (hs.field_nonneg h hg) (penalty_nonneg M) ?_
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm' ht.le)
    (by linarith only [hwy.1])).trans (hineq.trans_eq (by ring))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Gap
