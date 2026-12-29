module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Variation.Wedge.Sweep
public import UniqueCFT.Entropy.Loop.Corner.Force
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The two slanted edges make the same exterior turn at their
junction and at the two ends of the strip. Consequently all four
end contributions are read from the same infinite corner. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Variation.Wedge

open Filter MeasureTheory Real Set
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open UniqueCFT.Entropy.Sweep.Shoulder.Corner

def angle := π / 3
def projection := sin angle
def roof (y : ℝ) := |y| / (2 * projection)

theorem angle_mem : angle ∈ Ioo 0 (π/2) := by
  unfold angle
  constructor <;> linarith only [pi_pos]

theorem cosine : cos angle = 1 / 2 := Real.cos_pi_div_three

theorem square : projection ^ 2 = 3/4 := by
  have h := sin_sq_add_cos_sq angle
  rw [cosine] at h
  unfold projection
  linarith only [h]

theorem projection_pos : 0 < projection := acute_sine angle_mem

theorem projection_le : projection ≤ 1 := sin_le_one angle

theorem projection_lower : 1/2 ≤ projection := by
  nlinarith only [projection_pos, square]

theorem measurable_roof : Measurable roof := continuous_id'.abs.measurable.div_const _

theorem roof_mul (y : ℝ) : projection * roof y = |y| / 2 := by
  have hp := projection_pos
  unfold roof
  field_simp

theorem roof_bound {R y : ℝ} (hy : |y| < R) : |roof y| < R := by
  have hp := projection_pos
  unfold roof
  rw [abs_of_nonneg (by positivity : 0 ≤ |y| / (2 * projection))]
  exact lt_of_le_of_lt (div_le_self (abs_nonneg _) (by linarith only [projection_lower])) hy

theorem untied (R : ℝ) : TwoSided.Untied (Flux.active roof univ R) (Flux.clock roof) := by
  let m := (2 * projection)⁻¹
  filter_upwards with z
  filter_upwards [ae_avoid_line z 1 (-m) (-Flux.clock roof z) (.inl one_ne_zero),
    ae_avoid_line z 1 m (-Flux.clock roof z) (.inl one_ne_zero)] with a ha hb i hi _
  intro h
  let w := z + rotation a (embed i)
  change roof w.im - w.re = Flux.clock roof z at h
  rw [roof, div_eq_mul_inv] at h
  rcases le_total 0 w.im with hw | hw
  · rw [abs_of_nonneg hw] at h
    apply ha i hi
    change 1 * w.re + -m * w.im = _
    unfold m
    linarith only [h]
  rw [abs_of_nonpos hw] at h
  apply hb i hi
  change 1 * w.re + m * w.im = _
  unfold m
  linarith only [h]

variable {S : Finset Sweep.Site → ℝ} {M K : ℝ}

theorem mass_eq (hs : StripEntropy S M) (hf : Inner.FlipInvariant S) (he : ExteriorDecay S)
    (hk : 0 ≤ K) (hh : Step.HalfBound S K) :
    4 * projection * (∫ x in Ioi 0, Lo S angle x) = stripCeiling S := by
  have h := (one_force hs hf he hk hh (s := 0) le_rfl angle_mem).2
  change oneForce S 0 angle = _ at h
  rw [oneForce_zero hf angle_mem, cosine, mass] at h
  unfold projection
  linarith only [h]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Variation.Wedge
end
