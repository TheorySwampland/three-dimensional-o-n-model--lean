module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Near.Slice.Sample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Near.Radial.Bounds
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The regular part of the displacement quotient converges in
L¹ to the normal derivative on the upper half-space. The loss on
the time strip is estimated separately. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Slice

open Critical Filter MeasureTheory Real Set
open Critical.Interaction (radius)
open QFTInfra.Foundation (Point)
open MirrorCap.Shift (tick tick_time tick_zero before short)
open Planar.Recovery.Plane (future)
open Mean (Functional)
open scoped Topology

variable {A C d s : ℝ} {F : Point 2 → ℝ} {g q : ℝ → ℝ} {x : Point 2}

theorem radius_step (x : Point 2) (s : ℝ) :
    radius (x-tick s) = √(((x 0 - s)^2+x 1^2)+x 2^2) := by
  rw [radius,Fin.sum_univ_three]
  simp [tick]

theorem radius_derivative (hx : x ∈ future) :
    HasDerivAt (fun s => radius (x-tick s)) (-(x 0)/radius x) 0 := by
  have hx' : 0 < x 0 := hx
  have hp : 0 < (x 0 - 0)^2 + x 1^2 + x 2^2 := by rw [sub_zero]; positivity
  have h := (((((hasDerivAt_id' (0:ℝ)).const_sub (x 0)).pow 2).add_const
    (x 1^2)).add_const (x 2^2)).sqrt hp.ne'
  simp_rw [radius_step]
  refine h.congr_deriv ?_
  have hr := radius_step x 0
  rw [tick_zero,sub_zero] at hr
  rw [hr]
  norm_num
  ring

open Classical in
def part (F : Point 2 → ℝ) (s : ℝ) (x : Point 2) :=
  if s ∈ Ioc (0:ℝ) 1 ∧ s < x 0 then s⁻¹ * (F x - F (x-tick s)) else 0

theorem part_bound (h : Heat.Smooth d A C F) (hd : d ∈ Icc (0:ℝ) 3) (hC : 0 < C)
    (s : ℝ) (x : Point 2) : |part F s x| ≤ 27*C*Sphere.weight d x := by
  have hp := Sphere.weight_pos d x
  rw [part]
  split
  · rename_i hst
    obtain ⟨hs,ht⟩ := hst
    have hx := (before s x).mpr ht
    have hb := h.move s hs _ hx
    have hw := (short hd ⟨hs.1.le,hs.2⟩ (x := x-tick s) (le_of_lt hx)).2
    rw [sub_add_cancel] at hb hw
    rw [abs_mul,abs_of_pos (inv_pos.mpr hs.1),abs_sub_comm,inv_mul_le_iff₀ hs.1]
    exact hb.trans ((mul_le_mul_of_nonneg_left (hw.trans (mul_le_mul_of_nonneg_right
      (show 1+26*s ≤ 27 by linarith only [hs.2]) hp.le)) (mul_nonneg hC.le hs.1.le)).trans_eq
      (by ring))
  rw [abs_zero]
  positivity

theorem part_limit (hg : ∀ r, HasDerivAt g (q r) r) (he : ∀ x, F x = g (radius x)) (x : Point 2) :
    Tendsto (fun s => part F s x) (𝓝[>] 0) (𝓝 (angular q x)) := by
  by_cases hx : x ∈ future
  · have h : HasDerivAt (fun s => -F (x-tick s)) (angular q x) 0 := by
      simp_rw [he]
      refine ((hg _).comp 0 (radius_derivative hx)).neg.congr_deriv ?_
      rw [tick_zero,sub_zero,angular,indicator_of_mem hx]
      ring
    refine h.tendsto_slope_zero_right.congr' ?_
    filter_upwards [Ioc_mem_nhdsGT zero_lt_one,Ioo_mem_nhdsGT (show 0 < x 0 from hx)]
      with s hs ht
    rw [part,ite_eq_left (And.intro hs ht.2),smul_eq_mul,zero_add,tick_zero,sub_zero]
    ring
  rw [angular,indicator_of_notMem hx]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [part,ite_eq_right (fun h => hx (lt_trans hs h.2))]

theorem part_integrable (h : Heat.Smooth d A C F) (hd : d ∈ Ioc (3/2:ℝ) 3)
    (hC : 0 < C) (s : ℝ) : Integrable (part F s) := by
  have hm := h.smooth.continuous.measurable
  have hk : Measurable (part F s) := by
    unfold part
    exact Measurable.ite ((MeasurableSet.const _).inter (measurableSet_lt measurable_const
      (measurable_pi_apply 0))) (measurable_const.mul (hm.sub (hm.comp (by fun_prop)))) measurable_const
  exact ((Sphere.weight_integrable hd.1).const_mul (27*C)).mono' hk.aestronglyMeasurable
    (.of_forall fun x => part_bound h ⟨by linarith only [hd.1],hd.2⟩ hC s x)

theorem average_limit {φ : Functional} (hφ : Invariant φ)
    (h : Heat.Smooth d A C F) (hd : d ∈ Ioc (3/2:ℝ) 3) (hC : 0 < C)
    (hg : ∀ r, HasDerivAt g (q r) r) (he : ∀ x, F x = g (radius x))
    (hq : Measurable q) (hi : Integrable (fun x : Point 2 => q (radius x))) :
    Tendsto (fun s => Mean.eval φ (part F s)) (𝓝[>] 0)
      (𝓝 (Mean.eval φ (fun x => q (radius x))/4)) := by
  rw [← average_eval hφ hq hi]
  exact Mean.dominated φ (part_integrable h hd hC) (angular_integrable hq hi)
    ((Sphere.weight_integrable hd.1).const_mul (27*C))
    (part_bound h ⟨by linarith only [hd.1],hd.2⟩ hC) (.of_forall (part_limit hg he))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Slice
end
