module

public import ONModel3D.StatisticalMechanics.Cylinder.Shape.CenteredMode
public import ONModel3D.StatisticalMechanics.Cylinder.Shape.Origin
import ONModel3D.StatisticalMechanics.FixedCenter.Large.Response.Gap
import Mathlib.Tactic

/-! At frequency zero the transverse Ward identity bounds every component,
including the centered longitudinal component by susceptibility comparison. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Shape

open MeasureTheory ProbabilityTheory
open QuantumFieldTheory.SpinField.Critical.Activation (total fieldLaw continuous_total)
open FixedCenter.Large (prismMap)
open FixedCenter.Large.Response (integral_fieldLaw_eq_mean tilt level level_le_one
  variance_total_le covariance_total_transverse)

variable {N L : ℕ+} {β ρ m t : ℝ} {r : ℕ} [NeZero r]

theorem spectrum_origin (N L : ℕ+) (β ρ m : ℝ) (r : ℕ) [NeZero r] (t : ℝ) (i : Fin N) :
    spectrum N L β ρ m r t i 0 =
      variance (total i) (ensemble N L β ρ m r t) / volume L r := by
  rw [spectrum, variance_eq_integral (continuous_total i _).measurable.aemeasurable]
  refine congrArg (· / volume L r) (integral_congr_ae (.of_forall fun σ => ?_))
  have h := projection_deviation β ρ m t i (fun _ => 1) σ
  simp only [one_mul] at h
  simp only [fourier_zero, Complex.normSq_ofReal, ← h, centeredValue, projection, one_mul, total, sq]

theorem variance_homogeneous {T : Type} [AddCommGroup T] [Fintype T] {h : ℝ}
    (hN : 2 ≤ N.val) (hβ : 0 ≤ β) (q : Site →+ T) (hh : 0 < h) (i : Fin N) :
    variance (total i) (fieldLaw β q (0 : Fin N) h).toMeasure ≤
      (Fintype.card T : ℝ) * (1 / h) := by
  have hc : LeeYang.covariance (tilt β q (0 : Fin N) h) (total i) (total i) ≤
      Fintype.card T * (level β q (0 : Fin N) h / h) := by
    by_cases hi : i = 0
    · subst i
      let a : Fin N := ⟨1,hN⟩
      have ha : a ≠ 0 := fun h => absurd (congrArg Fin.val h) (by simp [a])
      exact variance_total_le β q hβ ha hh
    exact (covariance_total_transverse β q hi hh).le
  refine le_trans ?_ (hc.trans (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (level_le_one q β 0 h) hh.le) (Nat.cast_nonneg _)))
  rw [variance_eq_sub ((continuous_total i T).memLp_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)), LeeYang.covariance]
  simp only [Pi.pow_apply, sq, integral_fieldLaw_eq_mean]
  exact le_rfl

theorem spectrum_origin_le (hN : 2 ≤ N.val) (hβ : 0 ≤ β) (hρ : 0 < ρ) (hm : 0 < m)
    (ht : 0 < t) (i : Fin N) :
    spectrum N L β ρ m r t i 0 ≤ 1 / field L ρ m t := by
  rw [spectrum_origin, div_le_iff₀ (volume_pos L (NeZero.pos r)), mul_comm _ (volume L r)]
  have h := variance_homogeneous hN hβ (prismMap (r * L.val) L.val) (field_pos L hρ hm ht) i
  rw [volume, ← card_period]
  exact h

theorem scaled_origin_le (hN : 2 ≤ N.val) (hβ : 0 ≤ β) (hρ : 0 < ρ) (hm : 0 < m)
    (ht : 0 < t) (i : Fin N) :
    scaledSpectrum N L β ρ m r t i 0 ≤ 1 / (m * t) := by
  have hl := width_pos L
  rw [scaledSpectrum]
  refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (spectrum_origin_le hN hβ hρ hm ht i) (sq_nonneg _)) (by positivity : 0 ≤ ρ / m^2)).trans_eq ?_
  rw [field]
  field_simp

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Shape
end
