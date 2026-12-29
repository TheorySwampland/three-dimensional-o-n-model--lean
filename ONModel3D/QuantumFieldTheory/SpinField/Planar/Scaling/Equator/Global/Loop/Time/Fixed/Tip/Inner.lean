module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Fixed.Tip.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Fixed.Tip.Inner.Bound
import UniqueCFT.Entropy.Loop.Turn.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Comparing the mixed contact with an isolated shoulder retains
the whole horizontal force up to the tail priced at the smaller radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Fixed

open MeasureTheory Real Set
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open UniqueCFT.Entropy.Sweep.Shoulder

variable {S : Finset Sweep.Site → ℝ} {M r R b a : ℝ}

private theorem work_diagonal (hs : StripEntropy S M) (hi : Balance S (1/2))
    (hr : 0 < r) (hR : r ≤ R) (hb : b ∈ Ioc 0 (1/2:ℝ)) :
    (tail hs zero_lt_one hr R hb.1 (hb.2.trans_lt hi.angle)).work ≤
    (tail hs zero_lt_one hr r hb.1 (hb.2.trans_lt hi.angle)).work := by
  have hp := hb.2.trans_lt hi.angle
  have hm (y : ℝ) : fromLeft S r b R b y ≤ fromLeft S r b r b y :=
    sub_le_sub_left (TwoSided.pressure_antitone hs.submod hs.site
      (joint_measurableSet _ _ _ _) (joint_measurableSet _ _ _ _)
      (union_subset_union Subset.rfl (Turn.added_antitone hr ⟨hb.1,hp⟩ hR)) _) _
  have hsine := sin_pos_of_pos_of_lt_pi hb.1 hp
  have ht := tan_pos_of_pos_of_lt_pi_div_two (half_pos hb.1) (by linarith only [hp])
  have hy := Ioi_subset_Ioi (rise_nonneg hr.le b)
  simp only [tail,UniqueCFT.Geometry.ArcTail.work,one_mul]
  apply add_le_add
  · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    apply div_le_div_of_nonneg_right _ hsine.le
    exact integral_mono ((hi.integrable_left hs.submod hs.site hr (hr.trans_le hR) hb hb).mono_set hy)
      ((hi.integrable_left hs.submod hs.site hr hr hb hb).mono_set hy) hm
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  exact intervalIntegral.integral_mono_on hb.1.le
    ((integrable_gap hs.site r R b 0 b).continuousOn_mul (continuous_const.sub continuous_cos).continuousOn)
    ((integrable_gap hs.site r r b 0 b).continuousOn_mul (continuous_const.sub continuous_cos).continuousOn)
    fun φ _ => mul_le_mul_of_nonneg_left (hm _) (sub_nonneg.mpr (cos_le_one φ))

private theorem clip_inner (hs : StripEntropy S M) (r R b a : ℝ) :
    inner S r R b a - single S r b a =
      r^2 * ∫ θ in (0:ℝ)..a, sin θ * fromLeft S r b R b (rise r θ) := by
  have hi := (integrable_isolated hs.site r b 0 a).continuousOn_mul continuous_sin.continuousOn
  have hg := (integrable_gap hs.site r R b 0 a).continuousOn_mul continuous_sin.continuousOn
  rw [inner,single,clip,clip,← mul_sub]
  congr 1
  rw [sub_eq_iff_eq_add]
  refine Eq.trans ?_ (intervalIntegral.integral_add hg hi)
  apply intervalIntegral.integral_congr
  intro θ _
  simp only [Quiet.Chord.mixed,fromLeft]
  ring

theorem inner_tail (hs : StripEntropy S M) (hi : Balance S (1/2))
    (hr : 0 < r) (hR : r ≤ R) (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 1/16) :
    |inner S r R b a - single S r b a - r * force S r R b| ≤
      b/tan (a/2) * payment S r r b := by
  have hβ : b ∈ Ioc 0 (1/2:ℝ) := ⟨ha.trans_le hab,by linarith only [hb]⟩
  have hp := hβ.2.trans_lt hi.angle
  have ht := tan_pos_of_pos_of_lt_pi_div_two (half_pos ha) (by linarith only [hab,hp])
  have hh := (angular_tail (tail hs zero_lt_one hr R hβ.1 hp) ha hab).trans
    (work_diagonal hs hi hr hR hβ)
  rw [tail_force hs hi zero_lt_one hr (hr.trans_le hR) hβ] at hh
  have hw := tail_payment hs zero_lt_one hr r hβ.1 hp
  simp only [one_mul,tail,one_pow] at hh hw
  rw [clip_inner hs,← hw]
  convert (le_div_iff₀' ht).mpr hh using 1
  · rw [sq,mul_assoc]
  have hpos := hβ.1
  field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Fixed
end
