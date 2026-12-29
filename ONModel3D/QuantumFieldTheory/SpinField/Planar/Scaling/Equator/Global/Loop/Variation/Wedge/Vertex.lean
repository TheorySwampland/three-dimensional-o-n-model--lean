module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Variation.Wedge.Angle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The finite strip is contained in each infinite corner at the
ends of a slanted edge. The one-sided increment is therefore bounded
below by either corner reading at the corresponding arclength. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Variation.Wedge

open MeasureTheory Real Set
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Inner.Polygon Shoulder.Corner
open scoped ComplexConjugate

def mark (y : ℝ) := Complex.mk (roof y) y

def turn := Circle.exp (-angle)

variable {S : Finset Sweep.Site → ℝ} {M R y : ℝ} {w : ℂ}

theorem turn_re (w : ℂ) :
    (rotation turn w).re = (1 / 2) * w.re + projection * w.im := by
  rw [rotation_apply, turn, Circle.coe_exp, Complex.mul_re,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, cos_neg, sin_neg, cosine]
  unfold projection
  ring

theorem turn_im (w : ℂ) :
    (rotation turn w).im = (1 / 2) * w.im - projection * w.re := by
  rw [rotation_apply, turn, Circle.coe_exp, Complex.mul_im,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, cos_neg, sin_neg, cosine]
  unfold projection
  ring

theorem mark_rotated (hy : 0 ≤ y) :
    rotation turn (mark y) = ((y / projection : ℝ) : ℂ) := by
  have hm := roof_mul y
  rw [abs_of_nonneg hy] at hm
  apply Complex.ext
  · rw [turn_re, Complex.ofReal_re, eq_div_iff projection_pos.ne']
    change (1/2 * roof y + projection * y) * projection = y
    linarith only [hm, congrArg (· * y) square]
  rw [turn_im, Complex.ofReal_im]
  change 1/2 * y - projection * roof y = 0
  linarith only [hm]

theorem face_side (hw : w ∈ face R (7*R) roof) :
    |w.im| / 2 < projection * w.re :=
  (roof_mul w.im).symm.trans_lt (mul_lt_mul_of_pos_left hw.2.1 projection_pos)

theorem below (hw : w ∈ face R (7*R) roof) : (rotation turn w).im < 0 := by
  rw [turn_im]
  linarith only [face_side hw, le_abs_self w.im]

theorem center (hs : StripEntropy S M) (hy : 0 ≤ y) :
    Lo S angle (y / projection) ≤ read S R (7*R) roof y := by
  let A := (rotation turn) ⁻¹' sharp angle
  have ha : MeasurableSet A := (measurable_sharp _).preimage (rotation turn).continuous.measurable
  have hi : face R (7*R) roof ⊆ A := by
    intro w hw
    refine ⟨below hw, ?_⟩
    rw [turn_re, turn_im, cosine]
    change projection * (1/2 * w.re + projection * w.im) >
      1/2 * (1/2 * w.im - projection * w.re)
    linarith only [face_side hw, neg_le_abs w.im, congrArg (· * w.im) square]
  have he := rootCost_motion (A := A) (B := sharp angle) S turn 0
    (fun _ => by rw [add_zero]; rfl) (mark y)
  rw [add_zero, mark_rotated hy] at he
  exact he.trans_le (rootCost_antitone hs.submod hs.site (measurable_face measurable_roof _ _) ha hi _)

theorem end_vertex (hs : StripEntropy S M) (hf : Inner.FlipInvariant S)
    (hr : 0 ≤ R) (hy : 0 ≤ y) :
    Lo S angle ((R-y) / projection) ≤ read S R (7*R) roof y := by
  let A := (fun w => w + -mark R) ⁻¹' sharp angle
  have ha : MeasurableSet A := (measurable_sharp _).preimage (measurable_id'.add measurable_const)
  have hi : face R (7*R) roof ⊆ A := by
    intro w hw
    change w + -mark R ∈ sharp angle
    simp only [sharp, mark, mem_ofPred_eq, Complex.add_im, Complex.add_re, Complex.neg_re,
      Complex.neg_im, cosine]
    have hR := roof_mul R
    rw [abs_of_nonneg hr] at hR
    refine ⟨by linarith only [(abs_lt.mp hw.1).2], ?_⟩
    change projection * (w.re + -roof R) > 1/2 * (w.im + -R)
    linarith only [face_side hw, le_abs_self w.im, hR]
  have he := TwoSided.inside_translate S (-mark R) (A := A) (B := sharp angle)
    (fun _ => Iff.rfl) (mark y)
  have hz : mark y + -mark R =
      Complex.mk (-(cos angle) * ((R-y)/projection)) (-(sin angle) * ((R-y)/projection)) := by
    have hp := projection_pos
    apply Complex.ext
    · simp only [mark, Complex.add_re, Complex.neg_re, cosine, roof,
        abs_of_nonneg hy, abs_of_nonneg hr]
      field_simp
      ring
    change y + -R = -projection * ((R-y)/projection)
    rw [neg_mul, mul_div_cancel₀ _ hp.ne']
    ring
  rw [hz] at he
  rw [← Lo_slant hf]
  exact he.trans_le (rootCost_antitone hs.submod hs.site (measurable_face measurable_roof _ _) ha hi _)

theorem reflect (hf : Inner.FlipInvariant S) (R y : ℝ) :
    read S R (7*R) roof (-y) = read S R (7*R) roof y := by
  have he (w : ℂ) : ((1 : Circle) : ℂ) * conj w ∈ face R (7*R) roof ↔ w ∈ face R (7*R) roof := by
    simp only [Circle.coe_one, one_mul, face, mem_ofPred_eq, Complex.conj_re, Complex.conj_im,
      roof, abs_neg]
  have hz : ((1 : Circle) : ℂ) * conj (mark y) = mark (-y) := by
    apply Complex.ext <;> simp [mark, roof]
  have ht := rootCost_reflect hf 1 he (mark y)
  rw [hz] at ht
  exact ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Variation.Wedge
end
