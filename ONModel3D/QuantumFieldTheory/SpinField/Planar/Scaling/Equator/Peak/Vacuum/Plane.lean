module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Vacuum.Collision
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Comparison of the stereographic and planar kernels at strong
source. The pole cancels at the same radial cutoff. The two weighted
moments pay separately for the logarithm and the change of pairing. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Vacuum

open Filter Real Set MeasureTheory
open scoped Topology

/-- Here `L` is the inverse of the local magnetic length. -/
def curved (L : ℝ) (f : ℝ → ℝ) (r : ℝ) : ℝ :=
  -(4 * π * L ^ 3 * r ^ 2) * log (1 + r ^ 2 / (4 * L ^ 2)) * f r

def flat (g : ℝ → ℝ) (r : ℝ) : ℝ := -(π * r ^ 4) * g r

def sixth (f : ℝ → ℝ) (r : ℝ) : ℝ := r ^ 6 * |f r|

def fourth (f g : ℝ → ℝ) (r : ℝ) : ℝ := r ^ 4 * |f r - g r|

def budget (L : ℝ) (f g : ℝ → ℝ) (r : ℝ) : ℝ :=
  π / (4 * L) * sixth f r + π * L * fourth f g r

/-- The curved pairing can be cut off outside a large logarithmic
radius. Only two moments of that truncated profile enter the error. -/
structure Plane (f g : ℝ → ℝ) : Prop where
  left : Measurable f
  right : Measurable g
  high : IntegrableOn (sixth f) (Ioi 0)
  change : IntegrableOn (fourth f g) (Ioi 0)

variable {L ε : ℝ} {f g : ℝ → ℝ}

private theorem logarithm {x : ℝ} (hx : 0 ≤ x) :
    |x - log (1 + x)| ≤ x ^ 2 := by
  have hp := add_pos_of_pos_of_nonneg one_pos hx
  have hu := Real.log_le_sub_one_of_pos hp
  have hl := Real.one_sub_inv_le_log_of_pos hp
  rw [abs_of_nonneg (by linarith only [hu] : 0 ≤ x - log (1 + x))]
  refine (sub_le_sub_left hl _).trans ?_
  field_simp
  linarith only [pow_nonneg hx 3]

theorem curved_error (hL : 0 < L) (f g : ℝ → ℝ) (r : ℝ) :
    |curved L f r - L * flat g r| ≤ budget L f g r := by
  let u := r ^ 2 / (4 * L ^ 2)
  have hu : 0 ≤ u := by unfold u; positivity
  have he : curved L f r - L * flat g r =
      4 * π * L ^ 3 * r ^ 2 * (u - log (1 + u)) * f r +
        π * L * r ^ 4 * (g r - f r) := by
    unfold u curved flat
    field_simp
    ring
  rw [he]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 4 * π * L ^ 3 * r ^ 2)]
    refine (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (logarithm hu) (by positivity)) (abs_nonneg _)).trans_eq ?_
    unfold u sixth
    field_simp
  · rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ π * L * r ^ 4), abs_sub_comm]
    unfold fourth
    exact le_of_eq (mul_assoc _ _ _)

namespace Plane

theorem flat_integrable (h : Plane f g) (hε : 0 < ε) :
    IntegrableOn (flat g) (Ioi ε) := by
  have hb : IntegrableOn (fun r => π * ((ε ^ 2)⁻¹ * sixth f r + fourth f g r)) (Ioi 0) :=
    ((h.high.const_mul (ε ^ 2)⁻¹).add h.change).const_mul π
  have hm : Measurable (flat g) := by
    have hg := h.right
    unfold flat
    fun_prop
  refine (hb.mono_set (Ioi_subset_Ioi hε.le)).mono' hm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  have hs : ε ≤ r := le_of_lt hr
  have h₁ : r ^ 4 ≤ (ε ^ 2)⁻¹ * r ^ 6 := by
    rw [le_inv_mul_iff₀ (pow_pos hε 2)]
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hε.le hs 2) (by positivity :
      0 ≤ r ^ 4)).trans_eq (by ring)
  have ht : |g r| ≤ |f r| + |f r - g r| := by
    simpa only [sub_sub_cancel] using abs_sub (f r) (f r - g r)
  dsimp only [flat, sixth, fourth]
  rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg (by positivity : 0 ≤ π * r ^ 4),
    mul_assoc]
  apply mul_le_mul_of_nonneg_left _ pi_pos.le
  refine (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ r ^ 4)).trans ?_
  rw [mul_add, ← mul_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_right h₁ (abs_nonneg _)) le_rfl

theorem integral_error (h : Plane f g) (hL : 0 < L) (hε : 0 < ε) :
    |(∫ r in Ioi ε, curved L f r) - L * ∫ r in Ioi ε, flat g r| ≤
      π / (4 * L) * (∫ r in Ioi (0 : ℝ), sixth f r) +
      π * L * ∫ r in Ioi (0 : ℝ), fourth f g r := by
  have hi := h.high.const_mul (π / (4 * L))
  have hj := h.change.const_mul (π * L)
  have hm : IntegrableOn (budget L f g) (Ioi 0) := hi.add hj
  have hmeas : Measurable (fun r => curved L f r - L * flat g r) := by
    have hf := h.left
    have hg := h.right
    unfold curved flat
    fun_prop
  have hd : IntegrableOn (fun r => curved L f r - L * flat g r) (Ioi ε) := by
    refine (hm.mono_set (Ioi_subset_Ioi hε.le)).mono' hmeas.aestronglyMeasurable ?_
    exact ae_of_all _ fun r => by rw [Real.norm_eq_abs]; exact curved_error hL _ _ _
  have hf := (h.flat_integrable hε).const_mul L
  have hc : IntegrableOn (curved L f) (Ioi ε) := by
    simpa only [Pi.add_def, sub_add_cancel] using hd.add hf
  rw [← integral_const_mul, ← integral_sub hc hf, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (hm.mono_set (Ioi_subset_Ioi hε.le))
    (ae_of_all _ fun r => by rw [Real.norm_eq_abs]; exact curved_error hL f g r)).trans ?_
  have hp : 0 ≤ᵐ[volume.restrict (Ioi 0)] budget L f g :=
    ae_of_all _ fun r => (abs_nonneg _).trans (curved_error hL f g r)
  refine (setIntegral_mono_set hm hp (Eventually.of_forall (Ioi_subset_Ioi hε.le))).trans_eq ?_
  unfold budget
  rw [integral_add hi hj, integral_const_mul, integral_const_mul]

end Plane

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Vacuum
