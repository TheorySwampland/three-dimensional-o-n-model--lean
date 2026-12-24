module

public import ONModel3D.StatisticalMechanics.Stiffness.Strip.Norm
public import ONModel3D.StatisticalMechanics.Stiffness.Strip.Weighted
public import ONModel3D.StatisticalMechanics.Stiffness.Span.Slope
public import ONModel3D.StatisticalMechanics.Stiffness.Span.Dose
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Functions with continuous quadrant derivatives at inner angles whose norm of order
5/4, with the factor of both amplitudes, is bounded, and the averages of a row of
such functions, continuity/balance.md (4). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Strip

open MeasureTheory
open Color
open Mark (Axes)
open Stiffness.Span (sway portion rigidity)
open Local (star)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
open scoped ENNReal

variable {N : ℕ+} {β : ℝ} {E : Axes N} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {S : Finset Site} {k : Site}

/-- A function with the quadrant derivative D at the site k and the norm b of the derivative. -/
structure Steep (E : Axes N) (ν : ProbabilityMeasure (SpinConfiguration N)) (S : Finset Site)
    (k : Site) (F D : SpinConfiguration N → ℝ) (b : ℝ) : Prop where
  continuous : ContinuousOn F (Span.inner E (S : Set Site))
  continuous_deriv : ContinuousOn D (Span.inner E (S : Set Site))
  deriv : ∀ η ∈ Span.inner E (S : Set Site), HasDerivAt (fun θ => F (swirlAt E k θ η)) (D η) 0
  norm : eLpNorm (fun η => sway E k η * D η) low (shade E ν).toMeasure ≤ ENNReal.ofReal b

theorem measurable_sway (E : Axes N) (k : Site) : Measurable (sway E k) :=
  (Local.measurable_amplitude E.p k).mul (Local.measurable_amplitude E.q k)

theorem exists_average_steep (hpos : Span.IsPositive β E ν) {C c : ℝ} (hC : 0 ≤ C) (hc : 0 < c) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (S : Finset Site) (k : Site) (Q : Finset Site) (R : ℕ) (w : Site → ℝ)
      (F D : Site → SpinConfiguration N → ℝ), 1 ≤ R → (∀ x, |w x| ≤ 1) →
        (∀ x ∈ Q, ContinuousOn (F x) (Span.inner E (S : Set Site)) ∧
          ContinuousOn (D x) (Span.inner E (S : Set Site)) ∧
          (∀ η ∈ Span.inner E (S : Set Site), HasDerivAt (fun θ => F x (swirlAt E k θ η)) (D x η) 0) ∧
          ∫⁻ η, ENNReal.ofReal (|sway E k η * D x η| ^ (5/4 : ℝ)) ∂(shade E ν).toMeasure ≤
            ENNReal.ofReal (C * Real.exp (-(c * dist x k ^ (1/4 : ℝ))))) →
        Steep E ν S k (fun η => (∑ x ∈ Q, w x * F x η) / (R:ℝ) ^ 3)
          (fun η => (∑ x ∈ Q, w x * D x η) / (R:ℝ) ^ 3) (A / (R:ℝ) ^ 3) := by
  obtain ⟨A, hA, h⟩ := exists_row_norm (μ := (shade E ν).toMeasure) hC hc
  refine ⟨A, hA, fun S k Q R w F D hR hw hF => ⟨?_, ?_, fun η hη => ?_, ?_⟩⟩
  · exact (continuousOn_finsetSum _ fun x hx => continuousOn_const.mul (hF x hx).1).div_const _
  · exact (continuousOn_finsetSum _ fun x hx => continuousOn_const.mul (hF x hx).2.1).div_const _
  · exact (HasDerivAt.fun_sum fun x hx => ((hF x hx).2.2.1 η hη).const_mul (w x)).div_const _
  · have hR0 : (0:ℝ) < (R:ℝ) ^ 3 := by positivity
    have h1 := h (fun x η => w x * (sway E k η * D x η)) Q k (fun x hx => ?_) (fun x hx => ?_)
    · have e : (fun η => sway E k η * ((∑ x ∈ Q, w x * D x η) / (R:ℝ) ^ 3)) =
          ((R:ℝ) ^ 3)⁻¹ • fun η => ∑ x ∈ Q, w x * (sway E k η * D x η) := by
        funext η
        rw [Pi.smul_apply, smul_eq_mul, mul_div_assoc', Finset.mul_sum, div_eq_inv_mul]
        refine congrArg _ (Finset.sum_congr rfl fun x _ => ?_)
        ring
      rw [e, eLpNorm_const_smul, Real.eNorm_eq_ofReal (inv_nonneg.mpr hR0.le), div_eq_inv_mul,
        ENNReal.ofReal_mul (inv_nonneg.mpr hR0.le)]
      exact mul_le_mul_right h1 _
    · exact ((measurable_sway E k).aestronglyMeasurable.mul
        (aestronglyMeasurable_of_inner hpos (hF x hx).2.1)).const_mul _
    · refine (lintegral_mono fun η => ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (abs_nonneg _)
        ?_ (by norm_num))).trans (hF x hx).2.2.2
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (hw x)

/-- The derivatives of the raised heights of the first colour are small far away. -/
theorem exists_raised_slope (hβ : 0 < β) (hpos : Span.IsPositive β E ν)
    (hd : Span.HasDecay β E ν E.p) (ht : Retain.HasPowerTail β E ν E.p) :
    ∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧ ∀ (Λ : Finset Site), ∀ k ∈ neighborhood Λ, ∀ x ∈ neighborhood Λ,
      ∃ D : SpinConfiguration N → ℝ,
        ContinuousOn (fun η => Span.raised β Λ (amplitude E.p η) x)
          (Span.inner E (neighborhood Λ : Set Site)) ∧
        ContinuousOn D (Span.inner E (neighborhood Λ : Set Site)) ∧
        (∀ η ∈ Span.inner E (neighborhood Λ : Set Site), 0 < Span.raised β Λ (amplitude E.p η) x) ∧
        (∀ η ∈ Span.inner E (neighborhood Λ : Set Site),
          HasDerivAt (fun θ => Span.raised β Λ (amplitude E.p (swirlAt E k θ η)) x) (D η) 0) ∧
        ∫⁻ η, ENNReal.ofReal (|sway E k η * D η| ^ (5/4 : ℝ)) ∂(shade E ν).toMeasure ≤
          ENNReal.ofReal (C * Real.exp (-(c * dist x k ^ (1/4 : ℝ)))) := by
  obtain ⟨C₀, c, hC₀, hc, h0⟩ := Span.exists_portion hβ.le hd ht
  let r := rigidity β
  have hr : 0 < r := Span.rigidity_pos hβ
  let M := 1 + r
  let e₁ := Real.exp (c * 1 ^ (1/4 : ℝ))
  have he₁ : 0 < e₁ := Real.exp_pos _
  refine ⟨M * (1 + r * (C₀ * e₁)), c, by positivity, hc, fun Λ k hk x hx => ?_⟩
  obtain ⟨D, hD⟩ := Span.flows_first (E := E) hβ hk hx
  refine ⟨D, hD.continuous, hD.continuous_deriv, hD.positive, hD.deriv, ?_⟩
  let P (η : SpinConfiguration N) := portion β E.p (star k) x η
  let i : ℝ := if x = k then 1 else 0
  have hi : i ∈ Set.Icc (0:ℝ) 1 := by
    simp only [i]
    split_ifs <;> simp
  have hP (η) : P η ∈ Set.Icc (0:ℝ) 1 := Span.portion_mem hβ.le E.p (star k) x η
  have hs0 : 0 ≤ C₀ * e₁ * Real.exp (-(c * dist x k ^ (1/4 : ℝ))) := by positivity
  have h1 : ∫⁻ η, ENNReal.ofReal (P η) ∂(shade E ν).toMeasure ≤
      ENNReal.ofReal (C₀ * e₁ * Real.exp (-(c * dist x k ^ (1/4 : ℝ)))) := by
    refine (h0 x (max 0 (dist x k - 1)) (star k) (le_max_left _ _) fun w hw => ?_).trans
      (ENNReal.ofReal_le_ofReal ?_)
    · refine max_le dist_nonneg ?_
      have h2 := dist_triangle_right x k w
      have h3 : dist k w ≤ 1 := Span.dist_star hw
      linarith
    · rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hC₀
      exact Local.profile_shift hc.le dist_nonneg (le_max_left _ _) zero_le_one (by
        have := le_max_right 0 (dist x k - 1)
        linarith)
  have hi1 : i ≤ Real.exp (-(c * dist x k ^ (1/4 : ℝ))) := by
    by_cases hxk : x = k
    · subst hxk
      rw [dist_self, Real.zero_rpow (by norm_num), mul_zero, neg_zero, Real.exp_zero]
      exact hi.2
    · simp only [i, ite_eq_right hxk]
      exact (Real.exp_pos _).le
  calc ∫⁻ η, ENNReal.ofReal (|sway E k η * D η| ^ (5/4 : ℝ)) ∂(shade E ν).toMeasure
      ≤ ∫⁻ η, ENNReal.ofReal (M * (i + r * P η)) ∂(shade E ν).toMeasure := by
        refine lintegral_mono_ae ?_
        filter_upwards [Span.ae_inner hpos (neighborhood Λ : Set Site)] with η hη
        refine ENNReal.ofReal_le_ofReal ?_
        have h2 : |sway E k η * D η| ≤ i + r * P η := by
          refine (hD.bound η hη.1 hη.2).trans (mul_le_of_le_one_right
            (add_nonneg hi.1 (mul_nonneg hr.le (hP η).1)) ?_)
          exact (raised_mem hβ.le Λ E.norm_p η x).2
        have h3 : i + r * P η ≤ M :=
          add_le_add hi.2 (mul_le_of_le_one_right hr.le (hP η).2)
        have h4 : 0 ≤ i + r * P η := (abs_nonneg _).trans h2
        have hM : 1 ≤ M := by simp only [M]; linarith
        refine (Real.rpow_le_rpow (abs_nonneg _) h2 (by norm_num)).trans ?_
        rcases h4.eq_or_lt with h5 | h5
        · rw [← h5, Real.zero_rpow (by norm_num), mul_zero]
        · rw [show (5/4 : ℝ) = 1/4 + 1 by norm_num, Real.rpow_add h5, Real.rpow_one]
          refine mul_le_mul_of_nonneg_right ?_ h4
          refine (Real.rpow_le_rpow h4 h3 (by norm_num)).trans ?_
          exact (Real.rpow_le_rpow_of_exponent_le hM (by norm_num : (1/4:ℝ) ≤ 1)).trans_eq
            (Real.rpow_one M)
    _ = ENNReal.ofReal M * (ENNReal.ofReal i + ENNReal.ofReal r *
          ∫⁻ η, ENNReal.ofReal (P η) ∂(shade E ν).toMeasure) := by
        have e (η) : ENNReal.ofReal (M * (i + r * P η)) =
            ENNReal.ofReal M * (ENNReal.ofReal i + ENNReal.ofReal r * ENNReal.ofReal (P η)) := by
          rw [ENNReal.ofReal_mul (by positivity : 0 ≤ M),
            ENNReal.ofReal_add hi.1 (mul_nonneg hr.le (hP η).1), ENNReal.ofReal_mul hr.le]
        simp only [e]
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left measurable_const,
          lintegral_const, measure_univ, mul_one, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ _ := by
        rw [mul_assoc, ENNReal.ofReal_mul (by positivity : 0 ≤ M)]
        refine mul_le_mul_right ?_ _
        rw [add_mul, one_mul, ENNReal.ofReal_add (Real.exp_pos _).le (by positivity), mul_assoc r,
          ENNReal.ofReal_mul hr.le]
        exact add_le_add (ENNReal.ofReal_le_ofReal hi1) (mul_le_mul_right h1 _)

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Strip
end
