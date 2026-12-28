module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential.Delay
import Mathlib.Tactic.Linarith

/-! A finite-interval comparison for the positive delay law.
At a negative minimum of exp(-t) f(t), positivity propagates the
same exponential lower bound through the delayed average. The radial
coefficient then cancels, leaving a contradiction at the minimum. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential

open Filter MeasureTheory Set
open scoped Topology

namespace Delay

variable (D : Delay) {f : ℝ → ℝ} {ε T B a c : ℝ}

/-- A persistent positive initial surplus after comparing two loop readings. -/
def Surplus (f : ℝ → ℝ) (ε T : ℝ) : Prop :=
  ∀ t ∈ Icc 0 T, (∫ x in (0 : ℝ)..t, D.average f x) ≤ D.coefficient * (f t - ε)

private theorem improve (hf : Continuous f) (hs : D.Surplus f ε T)
    (hc : ∀ t, 0 ≤ t → c * Real.exp t ≤ f t) {t : ℝ} (ht : t ∈ Icc 0 T) :
    c * Real.exp t - c ≤ f t - ε := by
  apply le_of_mul_le_mul_left _ D.positive
  rw [← D.integral_average_exp]
  refine le_trans ?_ (hs t ht)
  have he : Continuous (fun s => c * Real.exp s) := continuous_const.mul Real.continuous_exp
  exact intervalIntegral.integral_mono_on ht.1
    ((D.continuous_average he).intervalIntegrable _ _)
    ((D.continuous_average hf).intervalIntegrable _ _)
    (fun s hs' => D.average_le he hf s (fun t ht' => hc t (hs'.1.trans ht'.1)))

/-- The exponential lower bound on the far tail extends all the way
back to zero, with no regularity of the delay law beyond compact support. -/
private theorem extend (hf : Continuous f) (he : 0 < ε) (hs : D.Surplus f ε T)
    (hT : 0 ≤ T) (ha : 0 < a) (htail : ∀ t, T ≤ t → -a * Real.exp t ≤ f t) :
    ∀ t, 0 ≤ t → -a * Real.exp t ≤ f t := by
  let g (t : ℝ) := f t / Real.exp t
  have hg : Continuous g := hf.div Real.continuous_exp (fun _ => (Real.exp_pos _).ne')
  obtain ⟨u, hu, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hT) hg.continuousOn
  have hc : -a ≤ g u := by
    by_contra! hbad
    have hb (t : ℝ) (ht : 0 ≤ t) : g u * Real.exp t ≤ f t := by
      rcases le_total t T with h | h
      · exact (le_div_iff₀ (Real.exp_pos t)).mp (hmin (show t ∈ Icc 0 T from ⟨ht, h⟩))
      · exact (mul_le_mul_of_nonneg_right hbad.le (Real.exp_pos _).le).trans (htail t h)
    have h := D.improve hf hs hb hu
    rw [show g u * Real.exp u = f u from div_mul_cancel₀ _ (Real.exp_pos u).ne'] at h
    linarith only [hbad, h, he, ha]
  intro t ht
  rcases le_total t T with h | h
  · exact (le_div_iff₀ (Real.exp_pos t)).mp (hc.trans (hmin (show t ∈ Icc 0 T from ⟨ht, h⟩)))
  · exact htail t h

/-- A fixed positive surplus is impossible even on a long enough finite
interval. Its required length is independent of the two fields. -/
theorem no_surplus (hB : 0 ≤ B) (he : 0 < ε) :
    ∃ T : ℝ, 0 ≤ T ∧ ∀ f : ℝ → ℝ, Continuous f → (∀ t, |f t| ≤ B) → ¬ D.Surplus f ε T := by
  obtain ⟨R, hR⟩ := exists_gt (D.coefficient * B / (ε / 2))
  have hR₀ := (div_nonneg (mul_nonneg D.positive.le hB) (half_pos he).le).trans hR.le
  let L := R + D.length
  let a := (ε / 2) / Real.exp L
  have ha : 0 < a := div_pos (half_pos he) (Real.exp_pos _)
  let T := max L (B / a)
  have hRL : R ≤ L := le_add_of_nonneg_right D.nonneg
  have hLT : L ≤ T := le_max_left _ _
  have hT := hR₀.trans (hRL.trans hLT)
  refine ⟨T, hT, fun f hf hb hs => ?_⟩
  have ht (t : ℝ) (ht : T ≤ t) : -a * Real.exp t ≤ f t := by
    have hh : B / a ≤ Real.exp t :=
      ((le_max_right _ _).trans ht).trans ((le_add_of_nonneg_right zero_le_one).trans
        (Real.add_one_le_exp t))
    rw [neg_mul]
    exact (neg_le_neg ((div_le_iff₀' ha).mp hh)).trans (abs_le.mp (hb t)).1
  have hx := D.extend hf he hs hT ha ht
  have hl (t : ℝ) (ht : t ∈ Icc 0 L) : ε / 2 ≤ f t := by
    have h₁ := D.improve hf hs hx (show t ∈ Icc 0 T from ⟨ht.1, ht.2.trans hLT⟩)
    have h₂ : a * Real.exp t ≤ ε / 2 :=
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ht.2) ha.le).trans_eq
        (div_mul_cancel₀ _ (Real.exp_pos _).ne')
    linarith only [h₁, h₂, ha]
  have hu : (∫ _ in (0 : ℝ)..R, ε / 2) ≤ ∫ x in (0 : ℝ)..R, D.average f x := by
    refine intervalIntegral.integral_mono_on hR₀ intervalIntegrable_const
      ((D.continuous_average hf).intervalIntegrable _ _) ?_
    intro s hs'
    rw [← D.average_const (ε / 2) s]
    exact D.average_le continuous_const hf s (fun t ht' =>
      hl t ⟨hs'.1.trans ht'.1, ht'.2.trans (add_le_add hs'.2 le_rfl)⟩)
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hu
  have hc := hu.trans (hs R ⟨hR₀, hRL.trans hLT⟩)
  have hu' := mul_le_mul_of_nonneg_left
    ((sub_le_self _ he.le).trans (abs_le.mp (hb R)).2) D.positive.le
  exact ((div_lt_iff₀ (half_pos he)).mp hR).not_ge (hc.trans hu')

end Delay

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential
end
