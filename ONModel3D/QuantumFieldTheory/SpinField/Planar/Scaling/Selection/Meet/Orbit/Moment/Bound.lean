module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest.Regular
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Moment.Interpolation
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Uniform moment bounds for centered readings and spatial increments. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading.Orbit.Moment

open Reference MeasureTheory Finset
open scoped Classical ENNReal

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {b : ℕ} {K : Channel b A} {hk : K.push q = q}
    {p : ℕ} {f : Hilbert q}

theorem step_pow (hk : K.push q = q) (t : ℕ) (f : Hilbert q) (hp : 1 ≤ p) :
    eLpNorm ((step hk ^ t) f) p q.toMeasure ≤ eLpNorm f p q.toMeasure := by
  induction t with
  | zero => rw [pow_zero]; exact le_rfl
  | succ j ih =>
    rw [pow_succ']
    exact (LocalTest.step_moment hk _ _ hp).trans ih

omit [Fintype A] [MeasurableSingletonClass A] [Nonempty A] in
theorem difference (g h : Hilbert q) (hp : 1 ≤ p) :
    eLpNorm (g - h : Hilbert q) p q.toMeasure ≤
      eLpNorm g p q.toMeasure + eLpNorm h p q.toMeasure := by
  rw [eLpNorm_congr_ae (Lp.coeFn_sub g h)]
  exact eLpNorm_sub_le (by exact_mod_cast hp)

theorem slice_bound (hk : K.push q = q) (j : ℕ) (f : Hilbert q) (hp : 1 ≤ p) :
    eLpNorm ((source hk).slice cubes j f) p q.toMeasure ≤
      eLpNorm f p q.toMeasure + eLpNorm f p q.toMeasure := by
  cases j with
  | zero =>
    exact (LocalTest.localize_moment hk _ f p hp).trans (le_add_of_nonneg_right bot_le)
  | succ j =>
    rw [Sample.slice,_root_.sub_apply]
    exact (difference _ _ hp).trans (add_le_add (LocalTest.localize_moment hk _ _ p hp)
      (LocalTest.localize_moment hk _ _ p hp))

theorem rough (hk : K.push q = q) (t : ℕ) (f : Hilbert q) (hp : 2 ≤ p) :
    eLpNorm (centered hk t f) p q.toMeasure ≤ eLpNorm f p q.toMeasure + eLpNorm f p q.toMeasure := by
  rw [centered]
  refine (difference _ _ (by omega : 1 ≤ p)).trans
    (add_le_add (step_pow hk t f (by omega)) ?_)
  rw [eLpNorm_congr_ae (Lp.coeFn_smul _ _),eLpNorm_const_smul]
  have ha : ⇑(Hilbert.tests q).one =ᵐ[q.toMeasure] fun _ => (1:ℝ) := by
    have h : ⇑(Hilbert.tests q).one =ᵐ[q.toMeasure] Set.univ.indicator (fun _ => (1:ℝ)) :=
      indicatorConstLp_coeFn (hs := MeasurableSet.univ) (hμs := measure_ne_top _ _)
    simpa using h
  rw [eLpNorm_congr_ae ha,eLpNorm_const' _ (by positivity) (by simp),measure_univ,
    ENNReal.one_rpow,mul_one,eNorm_one,mul_one]
  refine (show ‖(source hk).law f‖ₑ ≤ eLpNorm f 2 q.toMeasure from ?_).trans
    (eLpNorm_le_eLpNorm_of_exponent_le (by exact_mod_cast hp))
  rw [← Lp.eNorm_def,Real.eNorm_eq_ofReal_abs,← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (Hilbert.law_bound q (Reverse.positive hk) f)

theorem slice_moment (hk : K.push q = q) (j : ℕ) (hf : MemLp f p q.toMeasure)
    (hp : 1 ≤ p) :
    MemLp ((source hk).slice cubes j f) p q.toMeasure ∧
    lpNorm ((source hk).slice cubes j f) p q.toMeasure ≤ 2 * lpNorm f p q.toMeasure := by
  have h := slice_bound hk j f hp
  have hb := ENNReal.add_ne_top.mpr ⟨hf.ne,hf.ne⟩
  refine ⟨h.trans_lt (lt_top_iff_ne_top.mpr hb),?_⟩
  rw [two_mul,← toReal_eLpNorm,← toReal_eLpNorm,← ENNReal.toReal_add hf.ne hf.ne]
  exact ENNReal.toReal_mono hb h

omit [Fintype A] [MeasurableSingletonClass A] [Nonempty A] in
theorem bound {D : ℝ} (hD : 0 ≤ D) (hp : 2 ≤ p) {g : Hilbert q}
    (hg : MemLp g (↑(2*p : ℕ)) q.toMeasure) (hl : ‖g‖ ≤ D)
    {H : ℝ} (hu : lpNorm g (↑(2*p : ℕ)) q.toMeasure ≤ H) :
    lpNorm g p q.toMeasure ^ p ≤ D * H^(p-1) := by
  refine (interpolate hp hg).trans (mul_le_mul ?_ (pow_le_pow_left₀ lpNorm_nonneg hu _)
    (pow_nonneg lpNorm_nonneg _) hD)
  rw [Lp.norm_def] at hl
  exact hl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading.Orbit.Moment
end
