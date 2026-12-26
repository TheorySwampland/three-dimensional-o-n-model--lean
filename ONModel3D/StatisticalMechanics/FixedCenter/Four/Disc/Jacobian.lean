module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Disc.Definition
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! In polar coordinates the derivative of the new radius cancels
the new radial density up to the contraction of the squared radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Disc

open MeasureTheory Real Set
open scoped ENNReal

variable {u d r : ℝ}

def stretch (u d r : ℝ) := √(u*r^2+d)

theorem continuous_stretch (u d : ℝ) : Continuous (stretch u d) := by
  unfold stretch
  fun_prop

theorem stretch_pos (hu : 0 < u) (hd : 0 ≤ d) (hr : 0 < r) :
    0 < stretch u d r := sqrt_pos.mpr (by positivity)

theorem stretch_deriv (hu : 0 < u) (hd : 0 ≤ d) (hr : 0 < r) :
    HasDerivAt (stretch u d) (u*r/stretch u d r) r := by
  have h : HasDerivAt (fun x : ℝ => u*x^2 + d) (2*(u*r)) r := by
    simpa only [Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one, mul_left_comm] using
      ((((hasDerivAt_id' r).pow 2).const_mul u).add_const d)
  unfold stretch
  simpa only [mul_div_mul_left _ _ (two_ne_zero : (2:ℝ) ≠ 0)] using h.sqrt (by positivity)

theorem stretch_mono (hu : 0 < u) (d : ℝ) : MonotoneOn (stretch u d) (Ioi 0) :=
  fun _ hx _ _ h => sqrt_le_sqrt (add_le_add_left
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_of_lt hx) h 2) hu.le) _)

private theorem jacobian_le (hu : 1/2 ≤ u) (hd : 0 ≤ d) (hr : 0 < r) :
    ENNReal.ofReal (2*Real.pi*r) ≤ 2 * (ENNReal.ofReal (u*r/stretch u d r) *
      ENNReal.ofReal (2*Real.pi*stretch u d r)) := by
  have hu' : 0 < u := by linarith
  have hx := stretch_pos hu' hd hr
  have he : u*r/stretch u d r * (2*Real.pi*stretch u d r) = u * (2*Real.pi*r) := by
    field_simp
  rw [← ENNReal.ofReal_mul (by positivity), he,
    ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
  apply ENNReal.ofReal_le_ofReal
  linarith only [mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ 2*Real.pi*r)]

theorem lintegral_stretch (hu : 1/2 ≤ u) (hd : 0 ≤ d)
    {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ r, f (stretch u d r) ∂Normal.radial) ≤ 2 * ∫⁻ r, f r ∂Normal.radial := by
  have hu' : 0 < u := by linarith
  have h : ∀ r ∈ Ioi (0:ℝ),
      HasDerivWithinAt (stretch u d) (u*r/stretch u d r) (Ioi 0) r :=
    fun _ hr => (stretch_deriv hu' hd hr).hasDerivWithinAt
  have hs : stretch u d '' Ioi 0 ⊆ Ioi 0 := by
    rintro _ ⟨r,hr,rfl⟩
    exact stretch_pos hu' hd hr
  have hm : Measurable fun r => ENNReal.ofReal (2*Real.pi*r) := by fun_prop
  have hh : Measurable fun r => f (stretch u d r) := hf.comp (continuous_stretch _ _).measurable
  rw [Normal.radial, lintegral_withDensity_eq_lintegral_mul _ hm hh,
    lintegral_withDensity_eq_lintegral_mul _ hm hf]
  refine le_trans ?_ (mul_le_mul_right (lintegral_mono_set hs) _)
  rw [lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn measurableSet_Ioi h (stretch_mono hu' _),
    ← lintegral_const_mul' _ _ (by simp : (2:ℝ≥0∞) ≠ ⊤)]
  refine setLIntegral_mono' measurableSet_Ioi fun r hr => ?_
  simp only [Pi.mul_apply]
  exact (mul_le_mul_left (jacobian_le hu hd hr) _).trans_eq (by simp only [mul_assoc])

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Disc
end
