module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Variation.Stair.Band
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A single descending step tests all small turning angles. The
ramp has slope one and horizontal and vertical spans both R. Its
right horizontal ray agrees with that of every corner being tested. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Variation.Stair

open MeasureTheory Metric Real Set
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Inner.Polygon Shoulder.Corner

def ramp (R : ℝ) := {z : ℂ | z.im < 0 ∧ z.im < max z.re (-R)}

def exterior (β H : ℝ) := sharp β ∪ (ball 0 H)ᶜ

def reading (S : Finset Sweep.Site → ℝ) (R x : ℝ) := rootCost S (ramp R) (x : ℂ)

def clipped (S : Finset Sweep.Site → ℝ) (β H x : ℝ) := rootCost S (exterior β H) (x : ℂ)

theorem measurable_ramp (R : ℝ) : MeasurableSet (ramp R) :=
  (measurableSet_lt Complex.measurable_im measurable_const).inter
    (measurableSet_lt Complex.measurable_im (Complex.measurable_re.max measurable_const))

theorem measurable_exterior (β H : ℝ) : MeasurableSet (exterior β H) :=
  (measurable_sharp β).union measurableSet_ball.compl

variable {S : Finset Sweep.Site → ℝ} {M R H a b β : ℝ}

theorem ramp_subset (hβ : β ∈ Ioc 0 (1/16)) (hr : 2 * β * H ≤ R) :
    ramp R ⊆ exterior β H := by
  have hp : β ∈ Ioo 0 (π/2) := ⟨hβ.1, by linarith only [hβ.2,two_le_pi]⟩
  have hc : 1/2 ≤ cos β := by
    rw [← cos_pi_div_three]
    exact cos_le_cos_of_nonneg_of_le_pi hβ.1.le (by linarith only [pi_pos])
      (by linarith only [hβ.2,two_le_pi])
  have hn := acute_sine hp
  have he := sin_le hβ.1.le
  rintro z ⟨hz,hx⟩
  by_cases ht : z ∈ ball (0:ℂ) H
  · refine Or.inl ⟨hz, ?_⟩
    rw [mem_ball, dist_zero_right] at ht
    have hl : -H < z.re := neg_lt.mp ((neg_le_abs z.re).trans_lt
      ((Complex.abs_re_le_norm z).trans_lt ht))
    have hk := mul_le_mul_of_nonpos_right hc hz.le
    rcases le_total 0 z.re with h | h
    · exact (mul_neg_of_pos_of_neg (acute_cosine hp) hz).trans_le (mul_nonneg hn.le h)
    have hu := mul_le_mul_of_nonpos_right he h
    rcases lt_max_iff.mp hx with h' | h'
    · have hv := mul_le_mul_of_nonpos_right hβ.2 h
      linarith only [hk,h',h,hu,hv]
    have hm := mul_lt_mul_of_pos_left hl hβ.1
    linarith only [hk,h',hr,hu,hm]
  exact Or.inr ht

theorem reading_nonneg (hs : StripEntropy S M) (he : ExteriorDecay S) (R x : ℝ) :
    0 ≤ reading S R x := by
  refine (Lo_nonneg hs.submod hs.site he 0 x).trans
    (rootCost_antitone hs.submod hs.site (measurable_ramp R) (measurable_sharp 0) ?_ _)
  exact fun z hz => ⟨hz.1, by simpa only [cos_zero, sin_zero, zero_mul, one_mul] using
    (show z.im < 0 from hz.1)⟩

theorem reading_ge (hs : StripEntropy S M) (hβ : β ∈ Ioc 0 (1/16))
    (hr : 2 * β * H ≤ R) (x : ℝ) :
    clipped S β H x ≤ reading S R x :=
  rootCost_antitone hs.submod hs.site (measurable_ramp R) (measurable_exterior β H)
    (ramp_subset hβ hr) _

theorem clipped_le (hs : StripEntropy S M) (β H x : ℝ) : clipped S β H x ≤ Lo S β x :=
  rootCost_antitone hs.submod hs.site (measurable_sharp β) (measurable_exterior β H)
    subset_union_left _

theorem horizontal (hs : StripEntropy S M) {D : Set ℂ} (hd : MeasurableSet D) (a b : ℝ) :
    IntervalIntegrable (fun x : ℝ => rootCost S D (x : ℂ)) volume a b := by
  rw [intervalIntegrable_iff, uIoc]
  have hm := measurable_rootCost S (K := fun _ : ℝ => D) (measurable_snd hd)
    Complex.measurable_ofReal
  exact Integrable.of_bound hm.aestronglyMeasurable M
    (.of_forall fun _ => by rw [Real.norm_eq_abs]; exact rootCost_bound hs.site _ _)

theorem integrable_reading (hs : StripEntropy S M) (R a b : ℝ) :
    IntervalIntegrable (fun x => x * reading S R x) volume a b :=
  (horizontal hs (measurable_ramp R) a b).continuousOn_mul continuousOn_id

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Variation.Stair
end
