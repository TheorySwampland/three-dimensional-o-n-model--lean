module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest.Regular
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Moment.Series
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! After interpolation, the estimates for one input word work for
all positive integer exponents at least two. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading.Orbit.Moment

open Reference MeasureTheory Finset
open scoped Classical ENNReal

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {b : ℕ} {K : Channel b A} {hk : K.push q = q}
    {p : ℕ} {f : Hilbert q}

omit [Fintype A] [MeasurableSingletonClass A] [Nonempty A] in
theorem dominated {g : Hilbert q} (hp : 2 ≤ p) (hg : MemLp g (↑(2*p : ℕ)) q.toMeasure)
    {U D : ℝ} (hU : 0 ≤ U) (hD : 0 ≤ D)
    (hl : ‖g‖ ≤ D^p * U) (hu : lpNorm g (↑(2*p : ℕ)) q.toMeasure ≤ U) :
    lpNorm g p q.toMeasure ≤ D * U := by
  refine (pow_le_pow_iff_left₀ lpNorm_nonneg (by positivity) (show p ≠ 0 by omega)).mp ?_
  refine (bound (by positivity) hp hg hl hu).trans_eq ?_
  rw [mul_assoc,← pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ p),mul_pow]

omit [Fintype A] [MeasurableSingletonClass A] [Nonempty A] in
theorem two_le (hp : 2 ≤ p) (hf : MemLp f p q.toMeasure) :
    ‖f‖ ≤ lpNorm f p q.toMeasure := by
  have h := eLpNorm_le_eLpNorm_of_exponent_le (f := f) (μ := q.toMeasure)
    (show (2:ℝ≥0∞) ≤ p by exact_mod_cast hp)
  rw [Lp.norm_def]
  exact ENNReal.toReal_mono hf.ne h

theorem centered_slice (hk : K.push q = q) (t j : ℕ) (hf : MemLp f p q.toMeasure)
    (hp : 2 ≤ p) :
    MemLp ((source hk).slice cubes j (centered hk t f)) p q.toMeasure ∧
    lpNorm ((source hk).slice cubes j (centered hk t f)) p q.toMeasure ≤
      4 * lpNorm f p q.toMeasure := by
  have ha := ENNReal.add_ne_top.mpr ⟨hf.ne,hf.ne⟩
  have hm := rough hk t f hp
  have hc : MemLp (centered hk t f) p q.toMeasure := hm.trans_lt (lt_top_iff_ne_top.mpr ha)
  obtain ⟨hs,hu⟩ := slice_moment hk j hc (by omega)
  have he : lpNorm (centered hk t f) p q.toMeasure ≤ 2 * lpNorm f p q.toMeasure := by
    rw [two_mul,← toReal_eLpNorm,← toReal_eLpNorm,← ENNReal.toReal_add hf.ne hf.ne]
    exact ENNReal.toReal_mono ha hm
  refine ⟨hs,hu.trans ?_⟩
  rw [show (4:ℝ) = 2*2 by norm_num,mul_assoc]
  exact mul_le_mul_of_nonneg_left he (by norm_num)

theorem gain (hp : 2 ≤ p) (hk : K.push q = q) (t j : ℕ)
    (hf : MemLp f (↑(2*p : ℕ)) q.toMeasure) {D : ℝ} (hD : 0 ≤ D)
    (he : ‖(source hk).slice cubes j (centered hk t f)‖ ≤ D^p * ‖f‖) :
    lpNorm ((source hk).slice cubes j (centered hk t f)) p q.toMeasure ≤
      D * (4 * lpNorm f (↑(2*p : ℕ)) q.toMeasure) := by
  obtain ⟨hg,hg'⟩ := centered_slice hk t j hf (by omega)
  refine dominated hp hg (mul_nonneg (by norm_num) lpNorm_nonneg) hD (he.trans ?_) hg'
  exact mul_le_mul_of_nonneg_left ((two_le (by omega) hf).trans
    (le_mul_of_one_le_left lpNorm_nonneg (by norm_num))) (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading.Orbit.Moment
end
