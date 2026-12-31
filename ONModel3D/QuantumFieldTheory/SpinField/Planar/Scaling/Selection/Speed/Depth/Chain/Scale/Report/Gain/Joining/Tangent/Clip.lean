module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Gap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Clipping a pair at a common height charges the additive mixing
error to the fourth moments. The height may depend on the input. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Response

open MeasureTheory Recovery.Smooth.Exterior

private def clip (H x : ℝ) : ℝ := min x H / H

variable {H x y : ℝ}

private theorem range_clip (hh : 0 < H) (hx : 0 ≤ x) :
    clip H x ∈ Set.Icc (0:ℝ) 1 :=
  ⟨div_nonneg (le_min hx hh.le) hh.le,(div_le_one hh).mpr (min_le_right ..)⟩

private theorem clipped (hh : 0 < H) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    H^2 * (x*y) ≤ H^4 * (clip H x * clip H y) + (x^4 + y^4) := by
  by_cases h : x ≤ H ∧ y ≤ H
  · have he : H^2 * (x*y) = H^4 * (clip H x * clip H y) := by
      rw [clip,clip,min_eq_left h.1,min_eq_left h.2]
      field_simp
    rw [he]
    exact le_add_of_nonneg_right (by positivity)
  have hc := mul_nonneg (range_clip hh hx).1 (range_clip hh hy).1
  refine le_add_of_nonneg_of_le (mul_nonneg (by positivity) hc) ?_
  rcases le_total x y with he|he
  · have hu : H ≤ y := le_of_not_ge fun hu => h ⟨he.trans hu,hu⟩
    refine (mul_le_mul (pow_le_pow_left₀ hh.le hu 2) (mul_le_mul_of_nonneg_right he hy)
      (by positivity) (sq_nonneg y)).trans ?_
    rw [← sq,← pow_add]
    exact le_add_of_nonneg_left (by positivity)
  have hu : H ≤ x := le_of_not_ge fun hu => h ⟨hu,he.trans hu⟩
  refine (mul_le_mul (pow_le_pow_left₀ hh.le hu 2) (mul_le_mul_of_nonneg_left he hx)
    (by positivity) (sq_nonneg x)).trans ?_
  rw [← sq,← pow_add]
  exact le_add_of_nonneg_right (by positivity)

variable {μ : FieldLaw 2} {X Y : Field 2 → ℝ}

private theorem clipped_mean (hh : 0 < H) (hx : ∀ ω, 0 ≤ X ω) (hi : Integrable X μ.toMeasure) :
    H * (∫ ω, clip H (X ω) ∂μ.toMeasure) ≤ ∫ ω, X ω ∂μ.toMeasure := by
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg (.of_forall fun ω => mul_nonneg hh.le (range_clip hh (hx ω)).1)
    hi (.of_forall fun ω => ?_)
  dsimp only [clip]
  rw [mul_div_cancel₀ _ hh.ne']
  exact min_le_left ..

private theorem clip_measurable {m : MeasurableSpace (Field 2)}
    (h : Measurable[m] X) : Measurable[m] fun ω => clip H (X ω) :=
  (h.min measurable_const).div_const _

theorem mixing {t : ℕ} {d J δ L : ℝ} (hr : Remote μ d 1 J)
    (ht : 1 ≤ d*(t:ℝ)) (hd : 0 < δ) (he : d^J = δ^4) (hl : 0 ≤ L)
    (hx : Measurable[information (core 1)] X)
    (hy : Measurable[information (Recovery.Smooth.Exterior.outside t)] Y)
    (hX : ∀ ω, 0 ≤ X ω) (hY : ∀ ω, 0 ≤ Y ω)
    (ix : Integrable X μ.toMeasure) (iy : Integrable Y μ.toMeasure)
    (px : Integrable (fun ω => X ω ^ 4) μ.toMeasure)
    (py : Integrable (fun ω => Y ω ^ 4) μ.toMeasure)
    (ex : (∫ ω, X ω ^ 4 ∂μ.toMeasure) ≤ L^2)
    (ey : (∫ ω, Y ω ^ 4 ∂μ.toMeasure) ≤ L^2) :
    (∫ ω, X ω * Y ω ∂μ.toMeasure) ≤
      2 * (∫ ω, X ω ∂μ.toMeasure) * (∫ ω, Y ω ∂μ.toMeasure) + 3*δ^2*L := by
  suffices h : ∀ u > L, (∫ ω, X ω * Y ω ∂μ.toMeasure) ≤
      2 * (∫ ω, X ω ∂μ.toMeasure) * (∫ ω, Y ω ∂μ.toMeasure) + 3*δ^2*u by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have hp : 0 < 3*δ^2 := by positivity
    simpa only [mul_add,mul_div_cancel₀ _ hp.ne',add_assoc] using
      h (L+ε/(3*δ^2)) (lt_add_of_pos_right _ (div_pos hε hp))
  intro u hu
  let H := Real.sqrt u / δ
  have hu' := hl.trans_lt hu
  have hh : 0 < H := by dsimp [H]; positivity
  have hh' : H^2 * δ^2 = u := by
    rw [← mul_pow,show H*δ = Real.sqrt u from div_mul_cancel₀ _ hd.ne',Real.sq_sqrt hu'.le]
  let f (ω : Field 2) := clip H (X ω)
  let g (ω : Field 2) := clip H (Y ω)
  have hf (ω) : f ω ∈ Set.Icc (0:ℝ) 1 := range_clip hh (hX ω)
  have hg (ω) : g ω ∈ Set.Icc (0:ℝ) 1 := range_clip hh (hY ω)
  have hm := hr (r := 0) (t := t) (X := f) (Y := g) (by simpa using ht)
    (clip_measurable (by rw [Nat.cast_zero,add_zero]; exact hx)) (clip_measurable hy) hf hg
  rw [he] at hm
  have hi : Integrable (fun ω => f ω * g ω) μ.toMeasure := by
    refine (integrable_const (1:ℝ)).mono' ((clip_measurable
      (hx.mono (information_le _) le_rfl)).mul (clip_measurable
      (hy.mono (information_le _) le_rfl))).aestronglyMeasurable (.of_forall fun ω => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hf ω).1 (hg ω).1)]
    exact (mul_le_of_le_one_right (hf ω).1 (hg ω).2).trans (hf ω).2
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hh)
  rw [← integral_const_mul]
  refine (integral_mono_of_nonneg (.of_forall fun ω => mul_nonneg (sq_nonneg H)
    (mul_nonneg (hX ω) (hY ω))) ((hi.const_mul (H^4)).add (px.add py))
    (.of_forall fun ω => clipped hh (hX ω) (hY ω))).trans ?_
  rw [integral_add' (hi.const_mul (H^4)) (px.add py),integral_const_mul,integral_add' px py]
  have hz := pow_le_pow_left₀ hl hu.le 2
  refine (add_le_add (mul_le_mul_of_nonneg_left hm (by positivity))
    (add_le_add (ex.trans hz) (ey.trans hz))).trans ?_
  have hp := mul_le_mul (clipped_mean hh hX ix) (clipped_mean hh hY iy)
    (mul_nonneg hh.le (integral_nonneg fun ω => (hg ω).1)) (integral_nonneg hX)
  rw [mul_add (H^2) (2 * _ * _)]
  refine le_trans (b := H^2 * (2 * ((H * ∫ ω, f ω ∂μ.toMeasure) *
    (H * ∫ ω, g ω ∂μ.toMeasure))) + H^2 * (3*δ^2*u)) ?_ ?_
  · rw [← hh']
    exact le_of_eq (by ring)
  rw [mul_assoc 2 (∫ ω, X ω ∂μ.toMeasure)]
  exact add_le_add_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hp (by norm_num)) (sq_nonneg _)) _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Response
end
