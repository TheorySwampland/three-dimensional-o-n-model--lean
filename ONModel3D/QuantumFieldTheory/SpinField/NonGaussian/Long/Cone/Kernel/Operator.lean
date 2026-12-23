module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Kernel.Green
public import Mathlib.Analysis.Convolution
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-! The potential of a continuous function of compact support and the bounded operator that first multiplies by a potential. All integrals converge by the local integrability of the kernel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Kernel

open MeasureTheory Set Metric Filter
open scoped ENNReal Topology BoundedContinuousFunction Convolution

/-- Nonnegative continuous functions of compact support. -/
structure Test (v : Space → ℝ) : Prop where
  continuous : Continuous v
  compact : HasCompactSupport v
  nonneg : ∀ x, 0 ≤ v x

/-- The potential of a function. -/
def pot (U : Space → ℝ≥0∞) (f : Space → ℝ) (x : Space) : ℝ :=
  ∫ y, (U (x-y)).toReal * f y

variable {U : Space → ℝ≥0∞} {v f g : Space → ℝ} {x : Space} {C : ℝ}

theorem Green.locally (h : Green U) : LocallyIntegrable (fun x => (U x).toReal) volume := by
  refine (locallyIntegrable_iff).mpr fun K hK => ?_
  obtain ⟨r,hr⟩ := hK.isBounded.subset_ball 0
  have hi : IntegrableOn (fun x => (U x).toReal) (ball 0 r) volume := by
    refine integrable_toReal_of_lintegral_ne_top h.continuous.measurable.aemeasurable ?_
    exact h.mass_finite r
  exact hi.mono_set hr

theorem pot_eq (U : Space → ℝ≥0∞) (f : Space → ℝ) :
    pot U f = (fun x => (U x).toReal) ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] f := by
  funext x
  rw [convolution_eq_swap]
  rfl

theorem Green.pot_continuous (h : Green U) (hf : Continuous f) (hc : HasCompactSupport f) :
    Continuous (pot U f) := by
  rw [pot_eq]
  exact hc.continuous_convolution_right _ h.locally hf

theorem Green.integrable (h : Green U) (hf : Continuous f) (hc : HasCompactSupport f)
    (x : Space) : Integrable (fun y => (U (x-y)).toReal * f y) := by
  have hl : LocallyIntegrable (fun y => (U (x-y)).toReal) volume := by
    have he : (fun y => (U (x-y)).toReal) = fun y => (U (y-x)).toReal := by
      funext y; rw [h.swap]
    rw [he,locallyIntegrable_iff]
    intro K hK
    obtain ⟨r,hr⟩ := hK.isBounded.subset_ball x
    refine IntegrableOn.mono_set (t := ball x r) ?_ hr
    exact integrable_toReal_of_lintegral_ne_top
      (h.continuous.measurable.comp (measurable_id.sub_const x)).aemeasurable
      (ne_top_of_le_ne_top (h.mass_finite r) (h.mass_translate x x r))
  simpa only [smul_eq_mul,mul_comm] using hl.integrable_smul_left_of_hasCompactSupport hf hc

theorem Green.pot_mono (h : Green U) (hf : Continuous f) (hc : HasCompactSupport f)
    (hg : Continuous g) (hd : HasCompactSupport g) (hle : ∀ x, f x ≤ g x) (x : Space) :
    pot U f x ≤ pot U g x :=
  integral_mono (h.integrable hf hc x) (h.integrable hg hd x) fun y =>
    mul_le_mul_of_nonneg_left (hle y) ENNReal.toReal_nonneg

theorem pot_nonneg (hf : ∀ x, 0 ≤ f x) (x : Space) : 0 ≤ pot U f x :=
  integral_nonneg fun y => mul_nonneg ENNReal.toReal_nonneg (hf y)

theorem Test.bounded (hv : Test v) : ∃ C : ℝ, ∀ x, v x ≤ C := by
  obtain ⟨C,hC⟩ := hv.continuous.bounded_above_of_compact_support hv.compact
  exact ⟨C,fun x => (le_abs_self _).trans (hC x)⟩

theorem Test.outside (hv : Test v) : ∃ r : ℝ, ∀ x, x ∉ ball (0:Space) r → v x = 0 := by
  obtain ⟨r,hr⟩ := hv.compact.isCompact.isBounded.subset_ball 0
  exact ⟨r,fun x hx => image_eq_zero_of_notMem_tsupport fun ht => hx (hr ht)⟩

theorem Test.pot_bounded (hv : Test v) (h : Green U) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, pot U v x ≤ C := by
  obtain ⟨C,hC⟩ := hv.bounded
  obtain ⟨r,hr⟩ := hv.outside
  have hC0 : 0 ≤ C := (hv.nonneg 0).trans (hC 0)
  refine ⟨C*(mass U r).toReal,mul_nonneg hC0 ENNReal.toReal_nonneg,fun x => ?_⟩
  have hm : AEMeasurable (fun y => U (x-y)) (volume.restrict (ball 0 r)) :=
    (h.continuous.measurable.comp (measurable_const.sub measurable_id)).aemeasurable
  have hl : (∫⁻ y in ball 0 r, U (x-y)) ≤ mass U r := by
    simp_rw [h.swap x]
    exact h.mass_translate 0 x r
  have hf := ne_top_of_le_ne_top (h.mass_finite r) hl
  have hi : IntegrableOn (fun y => (U (x-y)).toReal) (ball 0 r) volume :=
    integrable_toReal_of_lintegral_ne_top hm hf
  calc pot U v x = ∫ y in ball 0 r, (U (x-y)).toReal * v y :=
        (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by rw [hr y hy,mul_zero]).symm
    _ ≤ ∫ y in ball 0 r, (U (x-y)).toReal * C :=
        setIntegral_mono (h.integrable hv.continuous hv.compact x).integrableOn (hi.mul_const C)
          fun y => mul_le_mul_of_nonneg_left (hC y) ENNReal.toReal_nonneg
    _ = C * ∫ y in ball 0 r, (U (x-y)).toReal := by rw [integral_mul_const,mul_comm]
    _ ≤ C*(mass U r).toReal := by
        refine mul_le_mul_of_nonneg_left ?_ hC0
        rw [integral_toReal hm (ae_lt_top' hm hf)]
        exact ENNReal.toReal_mono (h.mass_finite r) hl

theorem Test.weighted (hv : Test v) (f : Space →ᵇ ℝ) :
    Continuous (fun y => v y * f y) ∧ HasCompactSupport fun y => v y * f y :=
  ⟨hv.continuous.mul f.continuous,hv.compact.mul_right⟩

theorem Test.step_bound (hv : Test v) (h : Green U) (f : Space →ᵇ ℝ) (x : Space) :
    |pot U (fun y => v y * f y) x| ≤ ‖f‖ * pot U v x := by
  have hs (s : ℝ) : pot U (fun y => v y * s) x = s * pot U v x := by
    simp only [pot,← mul_assoc,integral_mul_const,mul_comm s]
  have hb (s : ℝ) := And.intro (hv.continuous.mul (continuous_const (y := s)))
    (hv.compact.mul_right (f' := fun _ => s))
  have hf := hv.weighted f
  refine abs_le.mpr ⟨?_,?_⟩
  · rw [← neg_mul,← hs]
    exact h.pot_mono (hb _).1 (hb _).2 hf.1 hf.2 (fun y => mul_le_mul_of_nonneg_left
      (neg_le_of_abs_le (f.norm_coe_le_norm y)) (hv.nonneg y)) x
  · rw [← hs]
    exact h.pot_mono hf.1 hf.2 (hb _).1 (hb _).2 (fun y => mul_le_mul_of_nonneg_left
      (le_of_abs_le (f.norm_coe_le_norm y)) (hv.nonneg y)) x

/-- A continuous function of compact support as a bounded function. -/
def Test.lift (hf : Test f) : Space →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup f hf.continuous hf.bounded.choose fun x => by
    rw [Real.norm_of_nonneg (hf.nonneg x)]; exact hf.bounded.choose_spec x

/-- The bounded potential of a test function. -/
def Test.pot (hf : Test f) (h : Green U) : Space →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (Kernel.pot U f)
    (h.pot_continuous hf.continuous hf.compact) (hf.pot_bounded h).choose fun x => by
      rw [Real.norm_of_nonneg (pot_nonneg hf.nonneg x)]
      exact (hf.pot_bounded h).choose_spec.2 x

theorem Test.pot_apply (hf : Test f) (h : Green U) (x : Space) :
    hf.pot h x = Kernel.pot U f x := rfl

/-- The product with the potential, read again as a bounded function. -/
def Test.map (hv : Test v) (h : Green U) (f : Space →ᵇ ℝ) : Space →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (Kernel.pot U fun y => v y * f y)
    (h.pot_continuous (hv.weighted f).1 (hv.weighted f).2)
    (‖f‖*(hv.pot_bounded h).choose) fun x => (hv.step_bound h f x).trans
      (mul_le_mul_of_nonneg_left ((hv.pot_bounded h).choose_spec.2 x) (norm_nonneg f))

theorem Test.map_apply (hv : Test v) (h : Green U) (f : Space →ᵇ ℝ) (x : Space) :
    hv.map h f x = Kernel.pot U (fun y => v y * f y) x := rfl

/-- Multiply by the potential and take the potential of the product. -/
def Test.step (hv : Test v) (h : Green U) : (Space →ᵇ ℝ) →L[ℝ] (Space →ᵇ ℝ) :=
  LinearMap.mkContinuous
    { toFun := hv.map h
      map_add' f g := by
        ext x
        change hv.map h (f+g) x = hv.map h f x + hv.map h g x
        rw [hv.map_apply,hv.map_apply,hv.map_apply,Kernel.pot,Kernel.pot,Kernel.pot,
          ← integral_add (h.integrable (hv.weighted f).1 (hv.weighted f).2 x)
            (h.integrable (hv.weighted g).1 (hv.weighted g).2 x)]
        exact integral_congr_ae (ae_of_all _ fun y => by
          change _ * (_ * (f y + g y)) = _
          ring)
      map_smul' c f := by
        ext x
        change hv.map h (c•f) x = c * hv.map h f x
        rw [hv.map_apply,hv.map_apply,Kernel.pot,Kernel.pot,← integral_const_mul]
        exact integral_congr_ae (ae_of_all _ fun y => by
          change _ * (_ * (c * f y)) = _
          ring) }
    (hv.pot_bounded h).choose fun f => by
      change ‖hv.map h f‖ ≤ _
      rw [mul_comm]
      refine (BoundedContinuousFunction.norm_le
        (mul_nonneg (norm_nonneg f) (hv.pot_bounded h).choose_spec.1)).mpr fun x => ?_
      exact (hv.step_bound h f x).trans
        (mul_le_mul_of_nonneg_left ((hv.pot_bounded h).choose_spec.2 x) (norm_nonneg f))

theorem Test.step_apply (hv : Test v) (h : Green U) (f : Space →ᵇ ℝ) (x : Space) :
    hv.step h f x = Kernel.pot U (fun y => v y * f y) x := hv.map_apply h f x

/-- Alternate potentials with multiplication by v, starting from the potential of b. -/
def chain (U : Space → ℝ≥0∞) (v b : Space → ℝ) : ℕ → Space → ℝ
  | 0 => pot U b
  | j+1 => pot U fun y => v y * chain U v b j y

theorem Test.step_power (hv : Test v) (h : Green U) (hb : Test f) (j : ℕ) :
    ((hv.step h)^j) (hb.pot h) = chain U v f j := by
  induction j with
  | zero => rw [pow_zero]; rfl
  | succ j ih =>
    funext x
    rw [pow_succ',mul_apply_eq_comp,hv.step_apply,chain,ih]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Kernel
end
