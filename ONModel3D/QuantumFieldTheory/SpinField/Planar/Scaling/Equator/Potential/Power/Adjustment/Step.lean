module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential.Power.Adjustment.Angle
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential.Power.Label.Time
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Multiply the pointwise rescaling estimate by a translated time
test. The time shift is paid by the Lipschitz constant of the test,
with the same local arm envelope at both apertures. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential

open Filter MeasureTheory Set
open scoped Topology

namespace Power

namespace Adjustment

def term (J : ℝ → ℝ → ℝ) (p : ℝ) (φ : ℝ → ℝ) (t x s : ℝ) :=
  φ (s - t) * read p (J s) x

variable {p c x z D : ℝ} {J : ℝ → ℝ → ℝ} {E φ : ℝ → ℝ}

theorem measurable_term (h : Adjustment J E z) (hp : 0 < p) (ht : Time φ) (t x : ℝ) :
    Measurable (term J p φ t x) := by
  let _ := probability hp
  have hm : Measurable (fun w : ℝ × ℝ => J w.1 (Real.exp x * w.2)) :=
    h.measurable.comp (show Measurable (fun w : ℝ × ℝ => (w.1, Real.exp x * w.2)) from
      measurable_fst.prodMk (measurable_const.mul measurable_snd))
  exact (ht.continuous.measurable.comp (measurable_id.sub_const t)).mul
    hm.stronglyMeasurable.integral_prod_right'.measurable

theorem integrable_term (h : Adjustment J E z) (hp : 0 < p) (hx : x ≤ z)
    (ht : Time φ) (hd : 0 ≤ D) (hb : ∀ s, |φ s| ≤ D)
    {I : Set ℝ} (hi : IntegrableOn E I) (t : ℝ) : IntegrableOn (term J p φ t x) I := by
  refine (hi.const_mul (D * Real.exp x ^ (2 / 3 : ℝ))).mono'
    (h.measurable_term hp ht t x).aestronglyMeasurable ?_
  refine .of_forall fun s => ?_
  have ha := (h.fixed hp hx s).2
  rw [term, Real.norm_eq_abs, abs_mul, abs_of_nonneg ha.1, mul_assoc D]
  exact mul_le_mul (hb _) ha.2 ha.1 hd

theorem test_step (h : Adjustment J E z) (hp : 0 < p) (hc : 0 ≤ c)
    (ht : Time φ) (hd : 0 ≤ D) (hb : ∀ s, |φ s| ≤ D)
    (hl : ∀ s r, |φ s - φ r| ≤ D * |s - r|) :
    ∀ᶠ u in 𝓝[>] (0 : ℝ), ∀ s t x : ℝ, x ≤ z →
      term J p φ (t+u) (x-c*u) s - term J p φ t x s ≤
        u * (D * (p*c + 2)) * Real.exp x ^ (2 / 3 : ℝ) * E s := by
  filter_upwards [h.step hp hc, self_mem_nhdsWithin] with u hu hu' s t x hx
  have hv : 0 < u := hu'
  have hy := sub_le_self x (mul_nonneg hc hv.le)
  have ha := (h.fixed hp (hy.trans hx) s).2
  have hr := Real.rpow_le_rpow (Real.exp_pos _).le (Real.exp_le_exp.mpr hy)
    (show (0 : ℝ) ≤ 2 / 3 by norm_num)
  have he := ha.2.trans (mul_le_mul_of_nonneg_right hr (h.nonnegative s))
  have hh := (le_abs_self _).trans (hl (s - (t+u)) (s - t))
  rw [show s - (t+u) - (s-t) = -u by ring, abs_neg, abs_of_pos hv] at hh
  have h₁ := (mul_le_mul_of_nonneg_right hh ha.1).trans
    (mul_le_mul_of_nonneg_left he (mul_nonneg hd hv.le))
  have h₂ := (mul_le_mul_of_nonneg_left (hu s x hx) (ht.nonnegative (s-t))).trans
    (mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hb _))
      (mul_nonneg (mul_nonneg hv.le (add_nonneg (mul_nonneg hp.le hc) zero_le_one))
        (mul_nonneg (Real.rpow_nonneg (Real.exp_pos _).le _) (h.nonnegative s))))
  unfold term
  linarith only [h₁, h₂]

end Adjustment

end Power

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential
end
