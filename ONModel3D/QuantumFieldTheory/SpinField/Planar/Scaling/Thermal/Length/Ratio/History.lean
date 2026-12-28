module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Ratio.Axis
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Density
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Meeting
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Range.Record

/-! Uniform charge history before the inverse-mass cutoff. A meeting
controls the product of the two axial amplitudes. Cancelling the
ordinary one with the density comparison leaves the same exponent
as the upper power for the box sum. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length

open Critical (pointDecayConstant pointDecayConstant_pos)
open NonGaussian.Budget StatisticalMechanics.PhaseDiagram
open NonGaussian (betaChi)
open NonGaussian.Threshold (boxDensity betaChi_pos)
open NonGaussian.Qualification (amplitude)
open NonGaussian.Long.Range

variable {β c D p B : ℝ} {i j : ℕ}

namespace Ratio

theorem floor (hb : β ∈ Set.Icc (betaChi / 2) betaChi) {n r : ℕ} (hr : r ≤ n) :
    Critical.Drop.axial (XY.freeState (betaChi / 2)) n ^ 2 ≤ amplitude (XY.freeState β) r := by
  have hβ := in_band hb
  have ht := half_pos betaChi_pos
  have hl : Critical.Drop.axial (XY.freeState (betaChi / 2)) n ≤
      Critical.Drop.axial (XY.freeState β) r :=
    (Threshold.free_twoPoint_mono ht.le hb.1 _).trans ((free_regular hβ).axial_antitone hr)
  exact (pow_le_pow_left₀ (free_axial_pos ht _).le hl 2).trans (square_le_amplitude hβ.1.le r)

private theorem log_density (hb : β ∈ Set.Ioc 0 betaChi) (i : ℕ) :
    Real.logb 2 (boxDensity (XY.freeState β) (2^i)) = dyadicLog (X β) i - 3*i := by
  change Real.logb 2 (X β (2^i) / (((2^i : ℕ) : ℝ)^3)) = _
  rw [Nat.cast_pow, Nat.cast_two, Real.logb_div (positive hb _).ne' (by positivity),
    Real.logb_pow, logb_two_pow, Nat.cast_ofNat]
  rfl

private theorem distant (h : Meeting D) (hc : 0 < c) (hd : Density D c) (hupp : Upper D p B)
    (hb : β ∈ Set.Icc (betaChi / 2) betaChi) (hij : i + h.L ≤ j)
    (hw : (2 : ℝ)^j * m β ≤ D) :
    dyadicLog (amplitude (XY.freeState β)) i - dyadicLog (amplitude (XY.freeState β)) j ≤
      p * ((j : ℝ) - i) + (B + 5 * Real.logb 2 h.K + Real.logb 2 pointDecayConstant -
        Real.logb 2 c) := by
  have hβ := in_band hb
  have hp (k : ℕ) : 0 < g β k := free_axial_pos hβ.1 _
  have hm (k : ℕ) : 0 < boxDensity (XY.freeState β) (2^k) :=
    div_pos (positive hβ _) (by positivity)
  have hd' (k : ℕ) := relative_pos hβ.1 k
  have hc' := pointDecayConstant_pos
  have hu : g β j ≤ pointDecayConstant * boxDensity (XY.freeState β) (2^j) :=
    Record.Axis.regular_upper (free_regular hβ) (one_le_pow₀ one_le_two)
  have hl : c * boxDensity (XY.freeState β) (2^i) ≤ g β i :=
    hd β hb _ (one_le_pow₀ one_le_two) (by
      simpa only [Nat.cast_pow,Nat.cast_two] using
        dyadic_mono hβ (show i ≤ j by omega) hw)
  have h₁ := Real.logb_le_logb_of_le one_lt_two (mul_pos hc (hm _)) hl
  have h₂ := Real.logb_le_logb_of_le one_lt_two (hp _) hu
  rw [Real.logb_mul hc.ne' (hm _).ne', log_density hβ] at h₁
  rw [Real.logb_mul hc'.ne' (hm _).ne', log_density hβ] at h₂
  have hK := h.pos
  have hi := hp i
  have hj := hp j
  have h₃ := Real.logb_le_logb_of_le one_lt_two
    (mul_pos (sq_pos_of_pos hi) (hd' i)) (h.pair hb hij hw)
  rw [Real.logb_mul (by positivity) (hd' i).ne',Real.logb_mul (by positivity) (hd' j).ne',
    Real.logb_mul (by positivity) (by positivity),Real.logb_mul (by positivity) (by positivity),
    Real.logb_pow,Real.logb_pow,Real.logb_pow,Real.logb_pow,
    Real.logb_div (by positivity) (by positivity),logb_two_pow,logb_two_pow] at h₃
  push_cast at h₃
  have he (k : ℕ) : relative β k = amplitude (XY.freeState β) (2^k) / g β k := rfl
  have ha := amplitude_pos hβ.1
  rw [he,he,Real.logb_div (ha _).ne' hi.ne',Real.logb_div (ha _).ne' hj.ne'] at h₃
  have h₄ := hupp β hb i j (by omega) hw
  unfold dyadicLog at *
  linarith only [h₁,h₂,h₃,h₄]

end Ratio

theorem Meeting.amplitude_history (h : Meeting D) (hc : 0 < c) (hd : Density D c)
    (hp : 0 ≤ p) (hu : Upper D p B) :
    ∃ M : ℝ, ∀ β ∈ Set.Icc (betaChi / 2) betaChi, ∀ i j : ℕ, i ≤ j →
      (2 : ℝ)^j * m β ≤ D →
      dyadicLog (amplitude (XY.freeState β)) i - dyadicLog (amplitude (XY.freeState β)) j ≤
        p * ((j : ℝ) - i) + M := by
  let a := g (betaChi / 2) h.L ^ 2
  let A := B + 5 * Real.logb 2 h.K + Real.logb 2 pointDecayConstant - Real.logb 2 c
  refine ⟨max (p * h.L + A) (-Real.logb 2 a),fun β hb i j hij hw => ?_⟩
  have hβ := in_band hb
  have ha := Ratio.amplitude_pos hβ.1
  rcases le_or_gt h.L j with hj | hj
  · let t := min i (j-h.L)
    have ht : t ≤ i := min_le_left _ _
    have h₁ := Ratio.distant h hc hd hu hb (i := t) (by unfold t; omega) hw
    have h₂ : dyadicLog (amplitude (XY.freeState β)) i ≤
        dyadicLog (amplitude (XY.freeState β)) t :=
      Real.logb_le_logb_of_le one_lt_two (ha _) (Ratio.amplitude_antitone hβ.1.le
        (Nat.pow_le_pow_right (by decide) ht))
    have h₃ : (i : ℝ) ≤ t + (h.L : ℝ) := by
      exact_mod_cast (show i ≤ t + h.L by unfold t; omega)
    have h₄ := le_max_left (p * h.L + A) (-Real.logb 2 a)
    unfold A at *
    linarith only [h₁,h₂,mul_le_mul_of_nonneg_left h₃ hp,h₄]
  · have hx : 0 < a := sq_pos_of_pos (free_axial_pos (half_pos betaChi_pos) _)
    have hl : a ≤ amplitude (XY.freeState β) (2^j) :=
      Ratio.floor hb (Nat.pow_le_pow_right (by decide) hj.le)
    have h₁ := Real.logb_le_logb_of_le one_lt_two hx hl
    have h₂ := Real.logb_le_logb_of_le one_lt_two (ha _) (Ratio.amplitude_le_one hβ.1.le (2^i))
    rw [Real.logb_one] at h₂
    unfold dyadicLog
    linarith only [h₁,h₂,le_max_right (p * h.L + A) (-Real.logb 2 a),
      mul_nonneg hp (sub_nonneg.mpr (Nat.cast_le.mpr hij : (i : ℝ) ≤ j))]

/-- One constant works at all temperatures and all endpoints of the
window. There is no prior ratio comparison in the hypotheses. -/
theorem Meeting.amplitude_regular (h : Meeting D) (hc : 0 < c) (hd : Density D c) (hp : 0 ≤ p)
    (hu : Upper D p B) :
    ∃ C > (0:ℝ), ∀ β ∈ Set.Icc (betaChi / 2) betaChi, ∀ j : ℕ, (2:ℝ)^j * m β ≤ D →
      NonGaussian.Charge.Regular (amplitude (XY.freeState β)) (-p) C (2^j) := by
  obtain ⟨M,hm⟩ := h.amplitude_history hc hd hp hu
  refine ⟨(2:ℝ)^p * (2:ℝ)^M,by positivity,fun β hb j hw => ?_⟩
  have hβ := in_band hb
  have ha := Ratio.amplitude_pos hβ.1
  apply (regular_iff_weight (by positivity)).mpr
  refine (weight_le_dyadicWeight ha (Ratio.amplitude_antitone hβ.1.le) hp j).trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Finset.sup'_le
  intro i hi
  apply (Real.logb_le_logb one_lt_two (mul_pos (by positivity) (ha _))
    (mul_pos (by positivity) (ha _))).mp
  rw [log_dyadic_term ha,Real.logb_mul (by positivity) (ha _).ne',
    Real.logb_rpow two_pos (by norm_num)]
  change _ ≤ M + dyadicLog (amplitude (XY.freeState β)) j
  linarith only [hm β hb i j (Finset.mem_Iic.mp hi) hw]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length
