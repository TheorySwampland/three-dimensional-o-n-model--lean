module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Slope.Interval
import Mathlib.MeasureTheory.Integral.Prod

/-! The covariance of the share and an increasing likelihood ratio controls
the weighted integral of the derivative, centerstep/slope.md (4). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Slope

open MeasureTheory Set

local notation "U" => Set.Icc (0 : ℝ) 1
local notation "μ" => (volume.restrict U)
variable {ρ R R' : ℝ → ℝ}

/-- The integrand of twice the covariance, on two independent draws. -/
def pair (ρ R : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  (p.1 - p.2) * (R p.1 - R p.2) * (ρ p.1 * ρ p.2)

theorem continuous_pair (hρ : ContinuousOn ρ U) (hR : ContinuousOn R U) :
    ContinuousOn (pair ρ R) (U ×ˢ U) := by
  have hp : MapsTo (Prod.fst : ℝ × ℝ → ℝ) (U ×ˢ U) U := fun _ h => h.1
  have hq : MapsTo (Prod.snd : ℝ × ℝ → ℝ) (U ×ˢ U) U := fun _ h => h.2
  exact ((continuousOn_fst.sub continuousOn_snd).mul
    ((hR.comp continuousOn_fst hp).sub (hR.comp continuousOn_snd hq))).mul
      ((hρ.comp continuousOn_fst hp).mul (hρ.comp continuousOn_snd hq))

theorem integral_pair (hρ : ContinuousOn ρ U) (hR : ContinuousOn R U) :
    (∫ p in U ×ˢ U, pair ρ R p ∂volume.prod volume) =
    2 * ((∫ x in U, x * R x * ρ x) * (∫ x in U, ρ x) -
      (∫ x in U, x * ρ x) * ∫ x in U, R x * ρ x) := by
  let a := fun x => x * R x * ρ x
  let b := fun x => x * ρ x
  let c := fun x => R x * ρ x
  have ha : Integrable a μ := ((continuousOn_id.mul hR).mul hρ).integrableOn_Icc
  have hb : Integrable b μ := (continuousOn_id.mul hρ).integrableOn_Icc
  have hc : Integrable c μ := (hR.mul hρ).integrableOn_Icc
  have hd : Integrable ρ μ := hρ.integrableOn_Icc
  have he : pair ρ R = fun p =>
      (a p.1 * ρ p.2 + ρ p.1 * a p.2) - (b p.1 * c p.2 + c p.1 * b p.2) := by
    funext p
    unfold pair a b c
    ring
  have h1 := (ha.mul_prod hd).add (hd.mul_prod ha)
  have h2 := (hb.mul_prod hc).add (hc.mul_prod hb)
  simp only [Pi.add_def] at h1 h2
  rw [he, ← Measure.prod_restrict, integral_sub h1 h2, integral_add (ha.mul_prod hd) (hd.mul_prod ha),
    integral_add (hb.mul_prod hc) (hc.mul_prod hb)]
  rw [integral_prod_mul a ρ, integral_prod_mul ρ a, integral_prod_mul b c, integral_prod_mul c b]
  unfold a b c
  ring

/-- A single integration by parts for the uniform density. -/
theorem weighted_identity (hR : Regular R R') :
    (∫ x in U, x * (1-x) * R' x) = 2 * (∫ x in U, x * R x) - ∫ x in U, R x := by
  have h : Regular (fun x => x * (1-x)) (fun x => 1 - 2*x) := by
    refine ⟨by fun_prop, fun x _ => ?_⟩
    exact (((hasDerivAt_id' x).mul ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id' x))).congr_deriv
      (by simp only [Pi.sub_apply]; ring)).hasDerivWithinAt
  have ht := (h.mul hR).integral_unit
  have h1 : ContinuousOn (fun x => x*(1-x) * R' x) U := h.cont.mul hR.slope
  have h2 : ContinuousOn (fun x => (1 - 2*x)*R x) U := h.slope.mul hR.cont
  have h3 : ContinuousOn (fun x => 2 * (x * R x)) U :=
    continuousOn_const.mul (continuousOn_id.mul hR.cont)
  rw [integral_unit_add h2 h1] at ht
  simp only [show ∀ x, (1 - 2*x)*R x = R x - 2 * (x * R x) by intro x; ring,
    integral_unit_sub hR.cont h3, integral_const_mul] at ht
  linarith

/-- A common upper bound for the reciprocal density pays twice for the
uniform covariance, once for each independent sample. -/
theorem covariance_bound {C : ℝ} (hρ : ContinuousOn ρ U)
    (hl : ∀ x ∈ U, 1 ≤ C * ρ x) (hn : (∫ x in U, ρ x) = 1)
    (hR : Regular R R') (hp : ∀ x ∈ U, 0 ≤ R' x) (hm : (∫ x in U, R x * ρ x) = 1) :
    (∫ x in U, x * (1-x) * R' x) ≤
      2 * C^2 * ((∫ x in U, x * (R x * ρ x)) - ∫ x in U, x * ρ x) := by
  have hmo := hR.mono hp
  have h1 := continuous_pair (continuousOn_const (c := (1 : ℝ))) hR.cont
  have h2 : ContinuousOn (fun p => C^2 * pair ρ R p) (U ×ˢ U) :=
    continuousOn_const.mul (continuous_pair hρ hR.cont)
  have hlt : (∫ p in U ×ˢ U, pair (fun _ => 1) R p ∂volume.prod volume) ≤
      ∫ p in U ×ˢ U, C ^ 2 * pair ρ R p ∂volume.prod volume := by
    have hs : IsCompact (U ×ˢ U) := isCompact_Icc.prod isCompact_Icc
    refine setIntegral_mono_on (h1.integrableOn_compact hs) (h2.integrableOn_compact hs)
      hs.measurableSet fun p h => ?_
    have h0 : 0 ≤ (p.1 - p.2) * (R p.1 - R p.2) := by
      rcases le_total p.2 p.1 with hy | hx
      · exact mul_nonneg (sub_nonneg.mpr hy) (sub_nonneg.mpr (hmo h.2 h.1 hy))
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hx) (sub_nonpos.mpr (hmo h.1 h.2 hx))
    have h3 := mul_le_mul (hl _ h.1) (hl _ h.2) zero_le_one (zero_le_one.trans (hl _ h.1))
    unfold pair
    linarith only [mul_le_mul_of_nonneg_left h3 h0]
  rw [integral_const_mul, integral_pair hρ hR.cont,
    integral_pair continuousOn_const hR.cont, hn, hm, integral_unit_const] at hlt
  simp only [mul_one, integral_unit_id, mul_assoc] at hlt
  rw [weighted_identity hR]
  linarith only [hlt]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Slope
end
