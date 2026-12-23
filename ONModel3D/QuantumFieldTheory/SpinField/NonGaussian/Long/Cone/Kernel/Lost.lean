module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Kernel.Cut

/-! The kernel of the part of the potential that is lost to the killing. It is an increasing limit of continuous kernels and represents the operator product of the resolvent with the step operator on every test function. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Kernel

open MeasureTheory Set Metric Filter
open scoped ENNReal Topology BoundedContinuousFunction

variable {U : Space → ℝ≥0∞} {v b : Space → ℝ} {x y z : Space} {n m : ℕ}

/-- The resolvent at rate one. -/
def Test.res (hv : Test v) (h : Green U) : (Space →ᵇ ℝ) →L[ℝ] (Space →ᵇ ℝ) :=
  Ring.inverse (1+hv.step h)

theorem ae_off (z : Space) : ∀ᵐ y : Space, y ≠ z := by
  filter_upwards [(countable_singleton z).ae_notMem volume] with y hy
  exact hy

variable (hv : Test v) (h : Green U) (hB : Bridged U v)
include hB

theorem Test.res_unit : IsUnit (1+hv.step h) := by
  simpa only [one_smul] using hv.unit h hB zero_le_one

theorem Test.res_left (f : Space →ᵇ ℝ) : hv.res h f + hv.res h (hv.step h f) = f := by
  have hk := congrArg (fun S : (Space →ᵇ ℝ) →L[ℝ] (Space →ᵇ ℝ) => S f)
    (Ring.inverse_mul_cancel _ (hv.res_unit h hB))
  rw [← map_add]
  exact hk

theorem Test.res_right (f : Space →ᵇ ℝ) : hv.res h f + hv.step h (hv.res h f) = f :=
  congrArg (fun S : (Space →ᵇ ℝ) →L[ℝ] (Space →ᵇ ℝ) => S f)
    (Ring.mul_inverse_cancel _ (hv.res_unit h hB))

theorem Test.res_comm (f : Space →ᵇ ℝ) : hv.res h (hv.step h f) = hv.step h (hv.res h f) :=
  add_left_cancel ((hv.res_left h hB f).trans (hv.res_right h hB f).symm)

theorem Test.res_pot (hb : Test b) (x : Space) :
    0 ≤ hv.res h (hb.pot h) x ∧ hv.res h (hb.pot h) x ≤ hb.pot h x := by
  have hk := hv.sandwich h hB zero_le_one (fun s hs => hv.unit h hB hs.1) hb x
  simpa only [one_smul] using! hk

theorem Test.lost_bound (f : Space →ᵇ ℝ) (hf : ∀ x, 0 ≤ f x) (x : Space) :
    0 ≤ hv.res h (hv.step h f) x ∧ hv.res h (hv.step h f) x ≤ hv.step h f x := by
  obtain ⟨hb,he⟩ := hv.step_pot h f hf
  rw [he]
  exact hv.res_pot h hB hb x

theorem Test.lost_mono (f g : Space →ᵇ ℝ) (hf : ∀ x, f x ≤ g x) (x : Space) :
    hv.res h (hv.step h f) x ≤ hv.res h (hv.step h g) x := by
  have hk := (hv.lost_bound h hB (g-f) (fun x => sub_nonneg.mpr (hf x)) x).1
  rw [map_sub,map_sub] at hk
  exact sub_nonneg.mp hk

omit hB in
/-- The kernel of the lost part. -/
def Test.lost (x y : Space) : ℝ≥0∞ :=
  ⨆ n : ℕ, ENNReal.ofReal (hv.res h (hv.step h (h.pole n y)) x)

omit hB in
theorem Test.lost_section (n : ℕ) :
    Continuous fun p : Space × Space => hv.res h (hv.step h (h.pole n p.2)) p.1 := by
  have hk : Continuous fun y => hv.res h (hv.step h (h.pole n y)) :=
    (hv.res h).continuous.comp ((hv.step h).continuous.comp (h.pole_continuous n))
  exact (hk.comp continuous_snd).eval continuous_fst

omit hB in
theorem Test.lost_measurable : Measurable fun p : Space × Space => hv.lost h p.1 p.2 :=
  Measurable.iSup fun n => (hv.lost_section h n).measurable.ennreal_ofReal

theorem Test.lost_step (x y : Space) :
    Monotone fun n : ℕ => ENNReal.ofReal (hv.res h (hv.step h (h.pole n y)) x) :=
  fun _ _ hn => ENNReal.ofReal_le_ofReal (hv.lost_mono h hB _ _ (fun _ => trunc_mono U hn _) x)

omit hB in
/-- The potentials of the capped kernels increase to the full potential. -/
theorem Green.cap_tendsto (hb : Test b) (z : Space) :
    Tendsto (fun n => ∫ y, b y * h.pole n y z) atTop (𝓝 (hb.pot h z)) := by
  have he : hb.pot h z = ∫ y, b y * (U (z-y)).toReal := by
    rw [hb.pot_apply,pot]
    exact integral_congr_ae (ae_of_all _ fun y => mul_comm _ _)
  rw [he]
  have hi := h.integrable hb.continuous hb.compact z
  refine tendsto_integral_of_dominated_convergence (fun y => (U (z-y)).toReal * b y)
    (fun n => ?_) hi (fun n => ?_) ?_
  · exact (hb.continuous.mul ((h.trunc_continuous n).comp
      (continuous_const.sub continuous_id))).aestronglyMeasurable
  · filter_upwards [ae_off z] with y hy
    rw [h.pole_apply,norm_mul,Real.norm_of_nonneg (hb.nonneg y),
      Real.norm_of_nonneg (trunc_nonneg ..),mul_comm]
    exact mul_le_mul_of_nonneg_right (ENNReal.toReal_mono
      (h.finite _ (sub_ne_zero.mpr hy.symm)) (min_le_left _ _)) (hb.nonneg y)
  · filter_upwards [ae_off z] with y hy
    have hf := h.finite _ (sub_ne_zero.mpr hy.symm)
    obtain ⟨N,hN⟩ := ENNReal.exists_nat_gt hf
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop N] with n hn
    rw [h.pole_apply,trunc,min_eq_left (hN.le.trans (by exact_mod_cast hn))]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Kernel
end
