module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Differential.Shortfall
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Return the density to the small-coordinate estimate. The probability paid
by the nonconstant part of the density is quadratic in the cutoff. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Differential

open MeasureTheory Set

local notation "U" => Icc (0 : ℝ) 1
variable {T D p : ℝ → ℝ} {r C L H : ℝ}

/-- The normalized one-dimensional large-ratio estimate in heat.md (7). -/
theorem ratio (hr : r ∈ U) (hp : ContinuousOn p U) (hp0 : ∀ t ∈ U, 0 ≤ p t)
    (hT : Measurable T) (hm : MonotoneOn T U) (h0 : 0 ≤ T 0) (hD : Measurable D)
    (hd : ∀ᵐ t ∂volume.restrict U, HasDerivAt T (D t) t)
    (hC : 0 ≤ C) (hL : 0 ≤ L) (hH : 0 ≤ H)
    (hb : ∀ v ∈ U, ∀ w ∈ U, p v ≤ C * (p w + L * v + H)) :
    (∫ t in U, small r t (T t) * p t) ≤
      4 * C * (∫ t in U, shortfall r t (D t) * p t) + C * (L * r ^ 2 + H) := by
  obtain ⟨w, hw, hw'⟩ := isCompact_Icc.exists_isMinOn ⟨r, hr⟩ hp
  let B := fun t => small r t (T t)
  let F := fun t => shortfall r t (D t)
  have hB : IntegrableOn B U := integrable_small r measurable_id hT
  have hF : IntegrableOn F U := integrable_shortfall r hm hD hd
  have hFp : IntegrableOn (fun t => F t * p t) U := by
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hp
    exact Integrable.mul_bdd hF (hp.aestronglyMeasurable measurableSet_Icc)
      ((ae_restrict_mem measurableSet_Icc).mono fun t ht => hM t ht)
  have h1 : (∫ t in U, B t * p t) ≤ C * (p w + L * r + H) * ∫ t in U, B t := by
    rw [← integral_const_mul]
    refine integral_mono_of_nonneg ?_ (Integrable.const_mul hB _) ?_
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      exact mul_nonneg (small_bounds _ _ _).1 (hp0 t ht)
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      dsimp only [B, small]
      split
      · rename_i h
        rw [one_mul, mul_one]
        refine (hb t ht w hw).trans ?_
        gcongr
        exact h.1
      · simp
  have h2 : p w * (∫ t in U, F t) ≤ ∫ t in U, F t * p t := by
    rw [← integral_const_mul]
    exact setIntegral_mono_on (Integrable.const_mul hF _) hFp measurableSet_Icc
      fun t ht => by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left (hw' ht) (shortfall_nonneg _ _ _)
  have h3 : (∫ t in U, B t) ≤ r := small_length hT hr.1 (fun _ _ h _ => h)
  have h4 := small_length_le_shortfall (r := r) hT hm h0 hD hd
  have h5 : p w * (∫ t in U, B t) ≤ 4 * ∫ t in U, F t * p t := by
    have h6 : (∫ t in U, B t) ≤ 4 * ∫ t in U, F t := h4
    linarith only [mul_le_mul_of_nonneg_left h6 (hp0 w hw), h2]
  refine h1.trans ?_
  calc
    _ = C * (p w * (∫ t in U, B t) + L * r * (∫ t in U, B t) + H * (∫ t in U, B t)) := by ring
    _ ≤ C * (4 * (∫ t in U, F t * p t) + L * r * r + H * 1) := by
      have := hr.1
      exact mul_le_mul_of_nonneg_left
        (add_le_add (add_le_add h5 (mul_le_mul_of_nonneg_left h3 (by positivity)))
          (mul_le_mul_of_nonneg_left (h3.trans hr.2) hH)) hC
    _ = _ := by simp only [F]; ring

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Differential
end
