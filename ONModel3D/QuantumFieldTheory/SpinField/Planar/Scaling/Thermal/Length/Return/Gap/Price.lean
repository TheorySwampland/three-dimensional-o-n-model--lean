module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Gap.Upper
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Gap.Moving
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Gap.Absorb
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Gap.Patch.Scale
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Gap.Retain

/-! Select one retained site on each mesh before evaluating the other
three edges there. The cost of a dose is quadratic, whereas the short
pair estimate gives a positive linear term. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Gap

open Collision Filter QFTInfra.Foundation
open FirstZero.Return (Tail)
open FirstZero.Orbit (stage cluster_le)
open FirstZero.Orbit.Gap (select_zone)
open Collision.Gap (Setting penalty patchAt gain edge deficit penalty_nonneg contrast lower)
open NonGaussian.Harmonic.Spatial (point)
open Cloud (Stage spot atom)
open scoped Topology

variable {ν : Path} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {U : Tail}
  {Γ : Ring.Gauge} {v y : Point 2} {u α C M t b : ℝ}

theorem retained_at (hs : Setting y v u α) (h : SampleAt ν S z μ Γ U)
    (hC : 256 ≤ C) (hr : Γ.Comparable (α*u) C) (hc : Return.Odd.CapacityAt ν z Γ C M)
    (ht : 0 < t) (hsmall : M * t ≤ 1/8) :
    ∃ (i : Stage → Site) (w : Point 2), w ∈ (patchAt Γ v u α).region ∧
      Tendsto (fun a : Stage => point a.2 (i a)) (stage U : Filter Stage) (𝓝 w) ∧
      ∀ᶠ a in (stage U : Filter Stage),
        let X := spot 0 a
        let V := spot v a
        let Y := spot y a
        let W := atom (i a)
        let K := Γ.kernel v (point a.2 (i a))
        let D := deficit (ν a.2) z a.2 X X V Y
        t * deficit (ν a.2) z a.2 X X V W * edge (ν a.2) z a.2 Y W ≤
          K * (D + penalty M * Γ.rate 1 * t^2 * Γ.rate (α*u)) + D * edge (ν a.2) z a.2 V W +
            2 * t^2 * edge (ν a.2) z a.2 X W ^ 2 * edge (ν a.2) z a.2 Y W := by
  have hd : 0 < (patchAt Γ v u α).width := div_pos hs.mul_pos (by norm_num)
  obtain ⟨i,w,hw,hi,hsel⟩ := select_zone U (patchAt Γ v u α) hd fun a j =>
    gain (ν a.2) z a.2 (spot 0 a) (spot v a) (spot y a) (atom j)
  refine ⟨i,w,hw,hi,?_⟩
  filter_upwards [hsel,upper_at hs h.control hC hr hc ht hsmall (cluster_le U) h.stage]
    with a hm hu
  dsimp only
  have hk := (hs.kernel_pos_at hm.1).le
  have hg := mul_le_mul_of_nonneg_left hm.2 hk
  rw [← mul_assoc, mul_comm (Γ.kernel _ _), hs.shape_mul_at hm.1, one_mul] at hg
  have hn (x) := (Cloud.cube_prob a.2 x a.1).1
  refine (retain (h.free a.2) z a.2 (hn 0) (hn v) (hn y) (Cloud.atom_nonneg _) ht).trans ?_
  refine add_le_add (add_le_add ?_ le_rfl) le_rfl
  refine (mul_le_mul_of_nonneg_left hg ht.le).trans ?_
  rw [mul_left_comm t]
  refine mul_le_mul_of_nonneg_left (hu.trans_eq ?_) hk
  unfold penalty
  ring

theorem field_nonneg_at (hs : Setting y v u α) (h : SampleAt ν S z μ Γ U) :
    0 ≤ field U ν z v y :=
  ge_of_tendsto (tendsto_deficit_at hs h) (Eventually.of_forall fun a =>
    deficit_nonneg (h.free a.2) _ _ (Cloud.cube_prob ..).1 (Cloud.cube_prob ..).1
      (Cloud.cube_prob ..).1 (Cloud.cube_prob ..).1)

theorem price_at (hs : Setting y v u α) (h : SampleAt ν S z μ Γ U)
    (hC : 256 ≤ C) (hr : Γ.Comparable (α*u) C) (hc : Return.Odd.CapacityAt ν z Γ C M)
    (ht : 0 < t) (hsmall : M * t ≤ 1/8) (hb : b < 2) {f V : ℝ}
    (hf : 0 < f) (hlo : f/4 ≤ Γ.kernel 0 v) (hhi : Γ.kernel 0 v ≤ f)
    (hV : Γ.rate (α*u) ≤ V*f) (hp : ∀ w ∈ (Collision.Gap.patchAt Γ v u α).region,
      Estimate U ν z [0,0] [v,w] (b * Γ.kernel 0 v ^ 2) ((2-b)/96 * f ^ 2) ∧
      |Γ.kernel 0 w - Γ.kernel 0 v| ≤ (2-b)/96 * f ∧ Γ.kernel 0 w ≤ 16*f ∧
      1/16 ≤ Γ.kernel w y) :
    t * ((2-b)/32) * f ^ 2 ≤
      512 * V * f * field U ν z v y + (256 * (penalty M * Γ.rate 1) * V^2 + 512) * t^2 * f^2 := by
  obtain ⟨i,w,hw,hi,he⟩ := retained_at hs h hC hr hc ht hsmall
  obtain ⟨hest,hclose,h₀w,hwy⟩ := hp w hw
  have hv : v ≠ w := dist_pos.mp ((half_pos hs.mul_pos).trans_le (hs.dist_v_at hw).1)
  have hy : y ≠ w := (dist_pos.mp ((by norm_num : (0:ℝ) < 1/2).trans_le (hs.dist_y_at hw).1)).symm
  have h₀ : 0 ≠ w := (norm_pos_iff.mp ((half_pos hs.pos).trans_le (hs.norm_w_at hw).1)).symm
  have hvw : Γ.kernel v w ≤ 16 * Γ.rate (α*u) := by
    have hd := (hs.dist_v_at hw).1
    rw [dist_eq_norm] at hd
    refine (h.control.dom (radius_pos (sub_ne_zero.mpr hv))).trans ?_
    refine (h.control.anti (div_pos hs.mul_pos (by norm_num : (0:ℝ) < 4)) ?_).trans
      (h.control.quarter hs.mul_pos)
    exact (show α*u/4 ≤ α*u/2 by linarith only [hs.mul_pos]).trans (hd.trans (norm_le_radius _))
  have hε : 0 ≤ (2-b)/96 * f ^ 2 := mul_nonneg
    (div_nonneg (sub_nonneg.mpr hb.le) (by norm_num)) (sq_nonneg _)
  obtain ⟨m,hm,hD⟩ := moving_patch_at hs h hi hw hest hε
  have hwv := moving_pair_at h hi hv
  have hwy' := moving_pair_at h hi hy
  have hxw := moving_pair_at h hi h₀
  rw [← h.joint_pair hy,
    joint_comm_on U h.toSeparatedBound (by simp [List.Disjoint,hy]),
    h.joint_pair hy.symm] at hwy'
  have hc' : ContinuousAt (Γ.kernel v) w :=
    (h.control.continuous (radius_pos (sub_ne_zero.mpr hv))).comp
      (f := fun x : Point 2 => Critical.Interaction.radius (v-x)) (x := w)
      (radius_continuous.comp (continuous_const.sub continuous_id)).continuousAt
  have hk := hc'.tendsto.comp hi
  have hd := tendsto_deficit_at hs h
  have hineq := le_of_tendsto_of_tendsto ((hD.const_mul t).mul hwy')
    (((hk.mul (hd.add_const (penalty M * Γ.rate 1 * t^2 * Γ.rate (α*u)))).add (hd.mul hwv)).add
      (((hxw.pow 2).const_mul (2*t^2)).mul hwy')) he
  have hm' := contrast hf hb hlo hhi hclose hm
  refine lower hf ht hwy (Ring.Control.kernel_pos Γ h₀).le h₀w (hs.kernel_pos_at hw).le hvw hV
    (field_nonneg_at hs h) (mul_nonneg (penalty_nonneg M) (Γ.pos zero_lt_one).le) ?_
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm' ht.le)
    (by linarith only [hwy])).trans (hineq.trans_eq (by ring))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Gap
