module

public import ONModel3D.StatisticalMechanics.Stiffness.Stem.Power
import ONModel3D.StatisticalMechanics.Stiffness.Stem.Tame
import ONModel3D.StatisticalMechanics.Stiffness.Stem.Oblique
import ONModel3D.StatisticalMechanics.Stiffness.Cut.Input
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Small inverse moments of the conditional means of both colours and of the
product of the two mean signs, uniform in the site. The mean signs are at least
the conditional means, continuity/span.md section 1. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Stem

open MeasureTheory
open Color (amplitude height magnet IsAligned)
open Mark (Axes)
open scoped InnerProductSpace

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)} {E : Axes N}

/-- The inverse power of a product against the inverse powers of smaller factors. -/
theorem inv_mul_rpow_le {x y X Y q : ℝ} (hx : 0 < x) (hy : 0 < y) (hX : x ≤ X) (hY : y ≤ Y)
    (hq : 0 ≤ q) : (X * Y) ^ (-q) ≤ x ^ (-(2 * q)) + y ^ (-(2 * q)) := by
  have hX0 := hx.trans_le hX
  have hY0 := hy.trans_le hY
  have h1 : (X * Y) ^ (-q) ≤ x ^ (-q) * y ^ (-q) := by
    rw [Real.mul_rpow hX0.le hY0.le]
    exact mul_le_mul (Real.rpow_le_rpow_of_nonpos hx hX (neg_nonpos.mpr hq))
      (Real.rpow_le_rpow_of_nonpos hy hY (neg_nonpos.mpr hq)) (Real.rpow_nonneg hY0.le _)
      (Real.rpow_nonneg hx.le _)
  have h2 (t : ℝ) (ht : 0 < t) : t ^ (-(2 * q)) = (t ^ (-q)) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le]
    exact congrArg _ (by push_cast; ring)
  rw [h2 x hx, h2 y hy]
  nlinarith only [h1, sq_nonneg (x ^ (-q) - y ^ (-q)), sq_nonneg (x ^ (-q)), sq_nonneg (y ^ (-q))]

/-- The conditional means and the velocity have a small inverse moment. -/
theorem hasSmallMoments (hβ : 0 < β) (hν : IsPhase β ν) (hE : IsAligned E ν) :
    HasSmallMoments β ν E := by
  have hN := Cut.two_le_of_axes E
  have hpq : 0 < ⟪E.q, magnetization ν⟫_ℝ := hE.equal ▸ hE.positive
  let u := unitSpin E.p E.norm_p
  let v := unitSpin E.q E.norm_q
  obtain ⟨c, hc, h⟩ := exists_height_moment hN hβ hν (u := u) hE.positive
  obtain ⟨c', hc', h'⟩ := exists_height_moment hN hβ hν (u := v) hpq
  let m := min c c'
  have hm : 0 < m := lt_min hc hc'
  have hm1 : m ≤ c := min_le_left _ _
  have hm2 : m ≤ c' := min_le_right _ _
  obtain ⟨C₁, h1⟩ := h (m / 4) (by positivity) (by linarith only [hm, hm1])
  obtain ⟨C₂, h2⟩ := h' (m / 4) (by positivity) (by linarith only [hm, hm2])
  obtain ⟨C₃, h3⟩ := h (2 * (m / 4)) (by positivity) (by linarith only [hm, hm1])
  obtain ⟨C₄, h4⟩ := h' (2 * (m / 4)) (by positivity) (by linarith only [hm, hm2])
  refine ⟨m / 4, max (max C₁ C₂) (C₃ + C₄), by positivity, fun x =>
    ⟨⟨(h1 x).1, (h1 x).2.trans ((le_max_left _ _).trans (le_max_left _ _))⟩,
      ⟨(h2 x).1, (h2 x).2.trans ((le_max_right _ _).trans (le_max_left _ _))⟩, ?_⟩⟩
  have hi := (h3 x).1.add (h4 x).1
  have hle : ∀ᵐ σ ∂ν.toMeasure, (magnet β 0 (amplitude E.p σ) x * magnet β 0 (amplitude E.q σ) x) ^
      (-(m / 4)) ≤ height β 0 (amplitude E.p σ) x ^ (-(2 * (m / 4))) +
        height β 0 (amplitude E.q σ) x ^ (-(2 * (m / 4))) := by
    filter_upwards [ae_regular hN hβ hν (u := u) hE.positive, ae_height_pos hN hβ hν (u := u) hE.positive,
      ae_regular hN hβ hν (u := v) hpq, ae_height_pos hN hβ hν (u := v) hpq] with σ e1 e2 e3 e4
    exact inv_mul_rpow_le (e2 x) (e4 x) (mul_le_of_le_one_left (e1.2 x).le (e1.1 x).2)
      (mul_le_of_le_one_left (e3.2 x).le (e3.1 x).2) (by positivity)
  have hmeas : Measurable fun σ => (magnet β 0 (amplitude E.p σ) x *
      magnet β 0 (amplitude E.q σ) x) ^ (-(m / 4)) :=
    ((Color.measurable_magnet hβ.le 0 u x).mul (Color.measurable_magnet hβ.le 0 v x)).pow_const _
  have hn (σ : SpinConfiguration N) : 0 ≤ (magnet β 0 (amplitude E.p σ) x *
      magnet β 0 (amplitude E.q σ) x) ^ (-(m / 4)) := Real.rpow_nonneg (mul_nonneg
    (Color.magnet_nonneg hβ.le le_rfl (Color.amplitude_nonneg _ σ) x)
      (Color.magnet_nonneg hβ.le le_rfl (Color.amplitude_nonneg _ σ) x)) _
  have hint := hi.mono' hmeas.aestronglyMeasurable (hle.mono fun σ h => by
    rw [Real.norm_of_nonneg (hn σ)]
    exact h)
  refine ⟨hint, (integral_mono_ae hint hi hle).trans ?_⟩
  rw [integral_add' (h3 x).1 (h4 x).1]
  exact (add_le_add (h3 x).2 (h4 x).2).trans (le_max_right _ _)

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Stem
end
