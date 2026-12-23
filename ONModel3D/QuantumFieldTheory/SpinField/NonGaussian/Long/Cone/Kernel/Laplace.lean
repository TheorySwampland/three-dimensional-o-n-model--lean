module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Kernel.Family

/-! The exponential integral of a law whose normalized moments are the iterated potentials of a bounded continuous reading. It equals the reading at the start minus its value at the first mark of the killed kernel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Kernel

open MeasureTheory Set Metric Filter
open scoped ENNReal NNReal Topology BoundedContinuousFunction

variable {U : Space → ℝ≥0∞} {v : Space → ℝ} {x y : Space}

/-- For distances at least that of x the kernel is smaller by the ratio of the distances. -/
theorem Green.ratio (h : Green U) (hx : x ≠ 0) (hn : ‖x‖ ≤ ‖y‖) :
    U y ≤ ENNReal.ofReal (‖x‖/‖y‖) * U x := by
  have hp := norm_pos_iff.mpr hx
  have hq := hp.trans_le hn
  have hc : 1 ≤ ‖y‖/‖x‖ := (one_le_div hp).mpr hn
  rw [h.radial y ((‖y‖/‖x‖)•x) (by
    rw [norm_smul,Real.norm_of_nonneg (by positivity),div_mul_cancel₀ _ hp.ne'])]
  refine (h.dilate _ hc x).trans_eq ?_
  rw [← ENNReal.ofReal_inv_of_pos (by positivity),inv_div]

/-- Iterated potentials of a reading, each after multiplication by v. -/
def steps (U : Space → ℝ≥0∞) (v H : Space → ℝ) : ℕ → Space → ℝ
  | 0 => H
  | j+1 => pot U fun y => v y * steps U v H j y

theorem Test.steps_power (hv : Test v) (h : Green U) (H : Space →ᵇ ℝ) (j : ℕ) :
    ((hv.step h)^j) H = steps U v H j := by
  induction j with
  | zero => rw [pow_zero]; rfl
  | succ j ih =>
    funext x
    rw [pow_succ',mul_apply_eq_comp,hv.step_apply,steps,ih]

/-- The rate as a function with values in the nonnegative reals. -/
def weight (v : Space → ℝ) (z : Space) : ℝ≥0 := (v z).toNNReal

theorem Test.weight_admissible (hv : Test v) : Walk.Admissible (weight v) := by
  obtain ⟨C,hC⟩ := hv.bounded
  exact ⟨hv.continuous.measurable.real_toNNReal,C.toNNReal,fun z => Real.toNNReal_le_toNNReal (hC z)⟩

variable (h : Green U) (hP : ∀ v, Test v → Bridged U v)

theorem Test.family_eq (hv : Test v) : family h hP (weight v) = hv.kill h :=
  (family_spec h hP hv.weight_admissible).1.unique h (hv.killed h (hP v hv))
    hv.continuous.measurable.ennreal_ofReal

/-- The value of a nonnegative reading at the first mark. -/
private theorem mark_nonneg (hv : Test v) (H : Space →ᵇ ℝ) (hH : ∀ y, 0 ≤ H y) (x : Space) :
    Integrable (fun y => (family h hP (weight v) x y * weight v y).toReal * H y) ∧
      hv.res h (hv.step h H) x =
        ∫ y, (family h hP (weight v) x y * weight v y).toReal * H y := by
  have hs := family_spec h hP hv.weight_admissible
  have hm : Measurable fun y => family h hP (weight v) x y * (weight v y : ℝ≥0∞) :=
    (left_section hs.1.measurable x).mul hv.weight_admissible.1.coe_nnreal_ennreal
  have hf := ne_top_of_le_ne_top ENNReal.one_ne_top (hs.2 x)
  have hi : Integrable (fun y => (family h hP (weight v) x y * weight v y).toReal * H y) :=
    (integrable_toReal_of_lintegral_ne_top hm.aemeasurable hf).mul_bdd (c := ‖H‖)
      H.continuous.aestronglyMeasurable (ae_of_all _ fun y => H.norm_coe_le_norm y)
  refine ⟨hi,?_⟩
  obtain ⟨hb,he⟩ := hv.step_pot h H hH
  have hk := hv.kill_test h (hP v hv) hb x
  have hn := (hv.res_pot h (hP v hv) hb x).1
  rw [he]
  refine (ENNReal.ofReal_eq_ofReal_iff hn (integral_nonneg fun y =>
    mul_nonneg ENNReal.toReal_nonneg (hH y))).mp (hk.symm.trans ?_)
  rw [ofReal_integral_eq_lintegral_ofReal hi
    (ae_of_all _ fun y => mul_nonneg ENNReal.toReal_nonneg (hH y)),hv.family_eq h hP]
  rw [hv.family_eq h hP] at hm hf
  refine lintegral_congr_ae ?_
  filter_upwards [ae_lt_top hm hf] with y hy
  rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg,ENNReal.ofReal_toReal hy.ne,
    ENNReal.ofReal_mul (hv.nonneg y),mul_assoc]
  rfl

/-- The Laplace transform at one of a law with these moments. -/
theorem laplace (hv : Test v) (H : Space →ᵇ ℝ) (x : Space) {ρ : Measure ℝ}
    (hρ : Moments ρ fun j => steps U v H j x) :
    ∫ t, Real.exp (-t) ∂ρ =
      H x - ∫ y, (family h hP (weight v) x y * weight v y).toReal * H y := by
  let L : (Space →ᵇ ℝ) →L[ℝ] ℝ := BoundedContinuousFunction.evalCLM ℝ x
  have hm : Moments ρ fun j => L (((hv.step h)^j) H) := by
    have he (j : ℕ) : L (((hv.step h)^j) H) = steps U v H j x :=
      congrFun (hv.steps_power h H j) x
    simpa only [he] using hρ
  have hr := hm.resolvent zero_le_one fun s hs => hv.unit h (hP v hv) hs.1
  simp only [one_mul,one_smul] at hr
  rw [hr]
  have hsplit : hv.res h H x + hv.res h (hv.step h H) x = H x :=
    congrArg (fun f : Space →ᵇ ℝ => f x) (hv.res_left h (hP v hv) H)
  let s := BoundedContinuousFunction.const Space ‖H‖
  obtain ⟨hi₁,h₁⟩ := mark_nonneg h hP hv (H+s)
    (fun y => neg_le_iff_add_nonneg.mp (neg_le_of_abs_le (H.norm_coe_le_norm y))) x
  obtain ⟨hi₂,h₂⟩ := mark_nonneg h hP hv s (fun _ => norm_nonneg H) x
  have hd : hv.res h (hv.step h H) x =
      hv.res h (hv.step h (H+s)) x - hv.res h (hv.step h s) x := by
    rw [map_add,map_add]
    exact (add_sub_cancel_right _ _).symm
  have hq : (∫ y, (family h hP (weight v) x y * weight v y).toReal * H y) =
      hv.res h (hv.step h H) x := by
    rw [hd,h₁,h₂,← integral_sub hi₁ hi₂]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    change _ = _ * (H y + s y) - _ * s y
    ring
  rw [hq]
  change hv.res h H x = _
  linarith

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Kernel
end
