module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Spectrum
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The linear term of an upper-edge variation detects changes of a
normalized spectral band. Approximation is required only for this
linear term. The cost may grow without bound along the approximants. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid

open Filter MeasureTheory Set
open scoped Topology ContDiff Real

/-- The shifted log frequency on the upper edge at c=1/2. -/
def frequency (t : ℝ) := Real.log (4 * Real.exp t / (1 - Real.exp t) ^ 2)

theorem continuous_frequency : ContinuousOn frequency (Iio 0) := by
  intro t ht
  have hx : 0 < 1 - Real.exp t := sub_pos.mpr (Real.exp_lt_one_iff.mpr ht)
  have ha : 0 < 4 * Real.exp t / (1 - Real.exp t) ^ 2 := by positivity
  exact ((continuousWithinAt_const.mul Real.continuous_exp.continuousWithinAt).div
    ((continuousWithinAt_const.sub Real.continuous_exp.continuousWithinAt).pow 2)
    (pow_ne_zero _ hx.ne')).log ha.ne'

/-- One side of the upper-edge pole already scans every logarithmic
frequency. -/
theorem frequency_surjective (v : ℝ) : ∃ t < (0 : ℝ), frequency t = v := by
  let y := Real.sqrt (1 + Real.exp v)
  have hy : y ^ 2 = 1 + Real.exp v := Real.sq_sqrt (by positivity)
  have hy' : 1 < y := by
    have hn : 0 ≤ y := Real.sqrt_nonneg _
    nlinarith [Real.exp_pos v]
  have hp : 0 < y + 1 := by linarith
  let x := (y - 1) / (y + 1)
  have hx : 0 < x := div_pos (sub_pos.mpr hy') hp
  have hl : x < 1 := (div_lt_one hp).mpr (by linarith)
  refine ⟨Real.log x, Real.log_neg hx hl, ?_⟩
  have he : 1 - x = 2 / (y + 1) := by unfold x; field_simp; ring
  have hq : 4 * x / (1 - x) ^ 2 = Real.exp v := by
    rw [he]
    unfold x
    field_simp
    nlinarith only [hy]
  rw [frequency, Real.exp_log hx, hq, Real.log_exp]

def variation (P : ℝ → ℝ) (s t : ℝ) :=
  (P s - P (s + frequency t)) / Real.cosh (t / 2) ^ 2

/-- Scalar linear coefficients accessible with some finite quadratic
cost in the normalized strip lower estimate. -/
def coefficients (d : ℝ → ℝ → ℝ) (D : ℝ) : Set ℝ :=
  {A | ∃ C : ℝ, 0 ≤ C ∧ ∀ u z : ℝ, z < (2 * u * A - u ^ 2 * C - D) / (2 * π) →
    ∃ᶠ a in atTop, z ≤ average (d a)}

variable {d : ℝ → ℝ → ℝ} {D A : ℝ} {P : ℝ → ℝ} {s : ℝ}

theorem coefficient_bound (hu : UpperTest d) (ha : A ∈ coefficients d D) :
    0 ≤ D ∧ (D = 0 → A = 0) := by
  obtain ⟨C, hC, h⟩ := ha
  have hle (u : ℝ) : 2 * u * A - u ^ 2 * C ≤ D :=
    sub_nonpos.mp (by simpa only [zero_mul] using
      (div_le_iff₀ (by positivity : 0 < 2 * π)).mp (hu.compare (h u)))
  refine ⟨by simpa using hle 0, fun hD => ?_⟩
  have hc : 0 < C + 1 := by positivity
  have hh := hle (A / (C + 1))
  rw [hD] at hh
  field_simp at hh
  nlinarith [mul_nonneg (sq_nonneg A) hC, sq_nonneg A]

/-- The real parts at the upper edge can be approximated in the
pairing with each compact test away from its pole. -/
def Trial (d : ℝ → ℝ → ℝ) (D : ℝ) (P : ℝ → ℝ) (s : ℝ) : Prop :=
  ∀ g : ℝ → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g → tsupport g ⊆ Iio (0 : ℝ) →
    (∫ t, g t * variation P s t) ∈ closure (coefficients d D)

theorem Trial.nonneg (h : Trial d D P s) (hu : UpperTest d) : 0 ≤ D := by
  have he := h 0 contDiff_const HasCompactSupport.zero (by simp)
  obtain ⟨_, ha⟩ := closure_nonempty_iff.mp ⟨_, he⟩
  exact (coefficient_bound hu ha).1

theorem Trial.constant (h : Trial d D P s) (hu : UpperTest d) (hc : Continuous P)
    (hz : D = 0) (x : ℝ) : P x = P s := by
  have hsub : closure (coefficients d D) ⊆ {0} :=
    closure_minimal (fun _ ha => (coefficient_bound hu ha).2 hz) isClosed_singleton
  have hv : ContinuousOn (variation P s) (Iio 0) := by
    apply ContinuousOn.div
    · exact continuousOn_const.sub (hc.comp_continuousOn
        (continuousOn_const.add continuous_frequency))
    · fun_prop
    · exact fun t _ => pow_ne_zero _ (Real.cosh_pos _).ne'
  have he : EqOn (variation P s) (fun _ => 0) (Iio 0) := by
    apply Measure.eqOn_open_of_ae_eq (μ := volume) _ isOpen_Iio hv continuousOn_const
    rw [EventuallyEq, ae_restrict_iff' measurableSet_Iio]
    apply isOpen_Iio.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (hv.locallyIntegrableOn measurableSet_Iio)
    exact fun g hg hk ht => hsub (h g hg hk ht)
  obtain ⟨t, ht, hva⟩ := frequency_surjective (x - s)
  have h₀ : variation P s t = 0 := he ht
  rw [variation, hva, add_sub_cancel] at h₀
  exact (sub_eq_zero.mp ((div_eq_zero_iff.mp h₀).resolve_right
    (pow_ne_zero _ (Real.cosh_pos _).ne'))).symm

variable {σ : Measure ℝ} {w : ℝ → ℝ}

theorem Spectrum.power_of_trials (h : Spectrum σ w) (hu : UpperTest d)
    (ht : ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      Trial d D (posterior σ w ψ) s) (hz : D = 0) :
    ∃ q : ℝ, (∀ t > (0 : ℝ), laplace σ t = laplace σ 1 * t ^ (-q)) ∧
      ∀ t, square σ w t = square σ w 0 * Real.exp (t * -q) := by
  apply h.power
  intro r hr n x y
  have hψ := h.band_test r n
  have he := (ht _ hψ.1 hψ.2).constant hu (h.continuous_band hr n) hz
  exact (he x).trans (he y).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid
end
