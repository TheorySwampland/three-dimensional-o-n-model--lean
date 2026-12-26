module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Annulus.Layer
import Mathlib.Tactic

/-! Remove the cutoff by monotone convergence. The inverse radius is
interpreted by real division at zero, so the convergence is pointwise. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Annulus

open MeasureTheory Filter
open scoped Topology ENNReal

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {r F G : X → ℝ}
    {h A a : ℝ}

omit [MeasurableSpace X] in
theorem eventually_clipped (r F : X → ℝ) (x : X) :
    ∀ᶠ n : ℕ in atTop, clipped r F (n:ℝ) x = F x / r x := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (r x)⁻¹)] with n hn
  rw [clipped,min_eq_right hn,div_eq_mul_inv,mul_comm]

namespace Input

variable (u : Input μ r F G h A)
include u

theorem quotient_measurable : AEStronglyMeasurable (fun x => F x / r x) μ :=
  by
    simp_rw [div_eq_mul_inv]
    exact u.first.aestronglyMeasurable.mul u.measurable.inv.aestronglyMeasurable

theorem quotient_nonneg : ∀ᵐ x ∂μ, 0 ≤ F x / r x := by
  filter_upwards [u.left,u.radius] with x hf hr using div_nonneg hf hr

theorem limit (ha : 0 < a) (hah : a ≤ h) :
    IntegrableOn (fun x => F x / r x) {x | r x ≤ a} μ ∧
      (∫ x in {x | r x ≤ a}, F x / r x ∂μ) ≤ 16*A*a/h^2 * ∫ x, G x ∂μ := by
  let ν := μ.restrict {x | r x ≤ a}
  let Y (n : ℕ) (x : X) := ENNReal.ofReal (clipped r F (n:ℝ) x)
  let Z (x : X) := ENNReal.ofReal (F x / r x)
  let L := 16*A*a/h^2 * ∫ x, G x ∂μ
  have hi (n : ℕ) : Integrable (clipped r F (n:ℝ)) ν :=
    (u.integrable_clipped (Nat.cast_nonneg n)).restrict
  have hm (n : ℕ) : AEMeasurable (Y n) ν := (hi n).aemeasurable.ennreal_ofReal
  have hmono : ∀ᵐ x ∂ν, Monotone fun n => Y n x := by
    filter_upwards [ae_restrict_of_ae u.left] with x hf i j hij
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (min_le_min (Nat.cast_le.mpr hij) le_rfl) hf)
  have ht : ∀ᵐ x ∂ν, Tendsto (fun n => Y n x) atTop (𝓝 (Z x)) := by
    refine ae_of_all _ fun x => tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_clipped r F x] with n hn
    exact congrArg ENNReal.ofReal hn.symm
  have hL : (∫⁻ x, Z x ∂ν) ≤ ENNReal.ofReal L := by
    refine le_of_tendsto' (lintegral_tendsto_of_tendsto_of_monotone hm hmono ht) fun n => ?_
    have hp : 0 ≤ᵐ[ν] clipped r F (n:ℝ) := ae_restrict_of_ae
      (u.clipped_nonneg (Nat.cast_nonneg n))
    unfold Y
    rw [← ofReal_integral_eq_lintegral_ofReal (hi n) hp]
    exact ENNReal.ofReal_le_ofReal (u.clipped_bound (Nat.cast_nonneg n) ha hah)
  have hz : 0 ≤ᵐ[ν] fun x => F x / r x := ae_restrict_of_ae u.quotient_nonneg
  have hf : Integrable (fun x => F x / r x) ν :=
    ⟨u.quotient_measurable.restrict,
      (hasFiniteIntegral_iff_ofReal hz).mpr (hL.trans_lt ENNReal.ofReal_lt_top)⟩
  have hG : 0 ≤ ∫ x, G x ∂μ := integral_nonneg_of_ae u.right
  have hA := u.nonneg
  have hp : 0 ≤ L := by unfold L; positivity
  refine ⟨hf,(ENNReal.ofReal_le_ofReal_iff hp).mp ?_⟩
  rw [ofReal_integral_eq_lintegral_ofReal hf hz]
  exact hL

end Input

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Annulus
end
