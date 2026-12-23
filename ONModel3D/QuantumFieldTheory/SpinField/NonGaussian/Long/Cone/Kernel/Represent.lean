module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Kernel.Lost

/-! The lost kernel represents its operator on every test function. The average of the capped kernels over their poles is a Bochner integral of bounded continuous functions, and the remaining cap is removed by dominated convergence. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Kernel

open MeasureTheory Set Metric Filter
open scoped ENNReal Topology BoundedContinuousFunction

variable {U : Space → ℝ≥0∞} {v b : Space → ℝ} {x y z : Space} {n m : ℕ}

/-- The capped potential of a test function. -/
def Test.capped (_ : Test b) (h : Green U) (n : ℕ) : Space →ᵇ ℝ := ∫ y, b y • h.pole n y

theorem Test.pole_integrable (hb : Test b) (h : Green U) (n : ℕ) :
    Integrable fun y => b y • h.pole n y :=
  (hb.continuous.smul (h.pole_continuous n)).integrable_of_hasCompactSupport hb.compact.smul_right

theorem Test.capped_read (hb : Test b) (h : Green U) (n : ℕ)
    (L : (Space →ᵇ ℝ) →L[ℝ] ℝ) : L (hb.capped h n) = ∫ y, b y * L (h.pole n y) := by
  rw [Test.capped,← L.integral_comp_comm (hb.pole_integrable h n)]
  exact integral_congr_ae (ae_of_all _ fun y => L.map_smul (b y) (h.pole n y))

theorem Test.capped_apply (hb : Test b) (h : Green U) (n : ℕ) (z : Space) :
    hb.capped h n z = ∫ y, b y * h.pole n y z :=
  hb.capped_read h n (BoundedContinuousFunction.evalCLM ℝ z)

theorem Test.capped_le (hb : Test b) (h : Green U) (n : ℕ) (z : Space) :
    hb.capped h n z ≤ hb.pot h z := by
  have hi (n : ℕ) : Integrable fun y => b y * h.pole n y z :=
    (hb.continuous.mul ((h.trunc_continuous n).comp
      (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport hb.compact.mul_right
  refine Monotone.ge_of_tendsto (f := fun n => hb.capped h n z) (fun n m hn => ?_)
    ((h.cap_tendsto hb z).congr fun n => (hb.capped_apply h n z).symm) n
  change hb.capped h n z ≤ hb.capped h m z
  rw [hb.capped_apply,hb.capped_apply]
  exact integral_mono (hi n) (hi m) fun y =>
    mul_le_mul_of_nonneg_left (trunc_mono U hn _) (hb.nonneg y)

variable (hv : Test v) (h : Green U)

theorem Test.step_capped (hb : Test b) (x : Space) :
    Tendsto (fun n => hv.step h (hb.pot h - hb.capped h n) x) atTop (𝓝 0) := by
  have he : (0:ℝ) = ∫ y, (U (x-y)).toReal * (v y * 0) := by simp
  rw [he]
  obtain ⟨hc,_⟩ := hv.step_pot h (hb.pot h) (fun x => pot_nonneg hb.nonneg x)
  refine tendsto_integral_of_dominated_convergence
    (fun y => (U (x-y)).toReal * (v y * hb.pot h y)) (fun n => ?_)
    (h.integrable hc.continuous hc.compact x) (fun n => ae_of_all _ fun y => ?_)
    (ae_of_all _ fun y => ?_)
  · have hw := hv.weighted (hb.pot h - hb.capped h n)
    exact (h.integrable hw.1 hw.2 x).aestronglyMeasurable
  · have h0 : 0 ≤ hb.capped h n y := by
      rw [hb.capped_apply]
      exact integral_nonneg fun z => mul_nonneg (hb.nonneg z) (trunc_nonneg ..)
    have h1 := hb.capped_le h n y
    change ‖(U (x-y)).toReal * (v y * (hb.pot h y - hb.capped h n y))‖ ≤ _
    rw [Real.norm_of_nonneg (mul_nonneg ENNReal.toReal_nonneg
      (mul_nonneg (hv.nonneg y) (sub_nonneg.mpr h1)))]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (sub_le_self _ h0)
      (hv.nonneg y)) ENNReal.toReal_nonneg
  · have ht := ((h.cap_tendsto hb y).congr fun n => (hb.capped_apply h n y).symm).const_sub
      (hb.pot h y)
    rw [sub_self] at ht
    exact (ht.const_mul (v y)).const_mul _

variable (hB : Bridged U v)
include hB

theorem Test.lost_test (hb : Test b) (x : Space) :
    (∫⁻ y, hv.lost h x y * ENNReal.ofReal (b y)) =
      ENNReal.ofReal (hv.res h (hv.step h (hb.pot h)) x) := by
  let L : (Space →ᵇ ℝ) →L[ℝ] ℝ := (BoundedContinuousFunction.evalCLM ℝ x).comp
    ((hv.res h).comp (hv.step h))
  have hL (f : Space →ᵇ ℝ) : L f = hv.res h (hv.step h f) x := rfl
  have hn (n : ℕ) (y : Space) : 0 ≤ L (h.pole n y) :=
    (hv.lost_bound h hB _ (fun z => trunc_nonneg U n _) x).1
  have hc (n : ℕ) : Continuous fun y => L (h.pole n y) := L.continuous.comp (h.pole_continuous n)
  have ht : Tendsto (fun n => ∫ y, b y * L (h.pole n y)) atTop (𝓝 (L (hb.pot h))) := by
    have hs : Tendsto (fun n => L (hb.pot h - hb.capped h n)) atTop (𝓝 0) := by
      refine squeeze_zero (fun n => ?_) (fun n => ?_) (Test.step_capped hv h hb x)
      · exact (hv.lost_bound h hB _ (fun z => sub_nonneg.mpr (hb.capped_le h n z)) x).1
      · exact (hv.lost_bound h hB _ (fun z => sub_nonneg.mpr (hb.capped_le h n z)) x).2
    have hk := hs.const_sub (L (hb.pot h))
    rw [sub_zero] at hk
    refine hk.congr fun n => ?_
    rw [map_sub,sub_sub_cancel,hb.capped_read]
  have hi (n : ℕ) : (∫⁻ y, ENNReal.ofReal (L (h.pole n y)) * ENNReal.ofReal (b y)) =
      ENNReal.ofReal (∫ y, b y * L (h.pole n y)) := by
    have hr : Integrable fun y => b y * L (h.pole n y) :=
      (hb.continuous.mul (hc n)).integrable_of_hasCompactSupport hb.compact.mul_right
    rw [ofReal_integral_eq_lintegral_ofReal hr
      (ae_of_all _ fun y => mul_nonneg (hb.nonneg y) (hn n y))]
    exact lintegral_congr fun y => by rw [mul_comm,ENNReal.ofReal_mul (hb.nonneg y)]
  have hm : (∫⁻ y, hv.lost h x y * ENNReal.ofReal (b y)) =
      ⨆ n : ℕ, ∫⁻ y, ENNReal.ofReal (L (h.pole n y)) * ENNReal.ofReal (b y) := by
    simp only [Test.lost,ENNReal.iSup_mul]
    exact lintegral_iSup (fun n => (hc n).measurable.ennreal_ofReal.mul
      hb.continuous.measurable.ennreal_ofReal) fun n m hnm y =>
        mul_le_mul_left (hv.lost_step h hB x y hnm) _
  rw [hm]
  simp_rw [hi]
  refine tendsto_nhds_unique (tendsto_atTop_iSup fun n m hnm => ?_)
    ((ENNReal.continuous_ofReal.tendsto _).comp ht)
  rw [← hi,← hi]
  exact lintegral_mono fun y => mul_le_mul_left (hv.lost_step h hB x y hnm) _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Kernel
end
