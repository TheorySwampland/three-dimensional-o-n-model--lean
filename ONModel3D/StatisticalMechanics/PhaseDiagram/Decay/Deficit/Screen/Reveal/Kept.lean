module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Screen.Reveal.Good
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Moments of the combinations of signals on the kept configurations. The Gaussian moments in
non-gaussianity/positive/coarse.md, after the reports have been summed out. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Screen

open MeasureTheory Finset Report

variable {V Ω I : Type} [Fintype V] [Fintype I] [MeasurableSpace Ω] {K : ℕ} {P : Protocol V K}
  {q : V → Ω → ℝ} {μ : Measure Ω} {W : V → ℝ} {E : Record K → Prop} {X : I → Ω → ℝ}
  {B ε η κ m β θ : ℝ} {n r : ℕ}

theorem tame_read (hq : Signal q) (v : V → ℝ) : Tame (read q v) := by
  refine ⟨Finset.measurable_fun_sum _ fun x _ => (hq.measurable x).const_mul _,
    ∑ x, |v x|, fun ω => (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)⟩
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (hq.bounded x ω)

theorem tame_centre {F : Ω → ℝ} (hF : Tame F) (m : ℝ) : Tame fun ω => F ω - m := by
  obtain ⟨h, C, hC⟩ := hF
  exact ⟨h.sub_const _, C + |m|, fun ω => (abs_sub _ _).trans (add_le_add_left (hC ω) _)⟩

theorem tame_exp {F : Ω → ℝ} (hF : Tame F) {b : ℝ} (hb : 0 < b) :
    Tame fun ω => Real.exp (|F ω| / b) := by
  obtain ⟨h, C, hC⟩ := hF
  refine ⟨(h.abs.div_const _).exp, Real.exp (C / b), fun ω => ?_⟩
  rw [Real.abs_exp]
  exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (hC ω) hb.le)

theorem tame_pow {F : Ω → ℝ} (hF : Tame F) (r : ℕ) : Tame fun ω => F ω ^ r := by
  obtain ⟨h, C, hC⟩ := hF
  exact ⟨h.pow_const r, C ^ r, fun ω => by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hC ω) r⟩

theorem even_pow_add_le {x y : ℝ} (hy : |y| ≤ β) (r : ℕ) :
    (x + y) ^ (2*r) ≤ 2 ^ (2*r) * (x ^ (2*r) + β ^ (2*r)) := by
  have hβ := (abs_nonneg y).trans hy
  rw [← (even_two_mul r).pow_abs, ← (even_two_mul r).pow_abs x]
  rcases le_total |x| β with h | h
  · refine (pow_le_pow_left₀ (abs_nonneg _) (((abs_add_le x y).trans (add_le_add h hy)).trans_eq
      (two_mul β).symm) _).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (by positivity)
  · refine (pow_le_pow_left₀ (abs_nonneg _) (((abs_add_le x y).trans
      (add_le_add le_rfl (hy.trans h))).trans_eq (two_mul |x|).symm) _).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity)

variable [IsProbabilityMeasure μ]

/-- The moments of a combination on the kept configurations. -/
theorem moment_survive (hq : Signal q) (hX : ∀ i, Measurable (X i))
    (h : Revealed P q μ W E B ε m n) (hθ : 0 < θ) {v : V → ℝ} (hv : ∀ x, |v x| ≤ θ * W x)
    (hβ : θ * (∑ x, W x) * η ≤ β) (hr : 1 ≤ r) (hrn : r ≤ n) :
    ∫ ω, survive P q μ E η X κ ω * (read q v ω - ∫ ω', read q v ω' ∂μ) ^ (2*r) ∂μ ≤
      2 ^ (2*r) * ((192 * θ * B * √r) ^ (2*r) + β ^ (2*r)) := by
  classical
  have hq' := hq.regular μ
  set c := ∫ ω', read q v ω' ∂μ
  have hZ : Tame fun ω => (read q v ω - c) ^ (2*r) := tame_pow (tame_centre (tame_read hq v) c) _
  rw [integral_survive hq hX hZ.integrable, P.total_eq hq' _ fun _ => true]
  let D := fun ξ => P.cond q μ K (fun _ => read q v) ξ - c
  have h1 (ξ : Record K) (ω : Ω) : good P q μ E η X κ ξ ω * (read q v ω - c) ^ (2*r) ≤
      2 ^ (2*r) * ((if E ξ then D ξ ^ (2*r) else 0) + β ^ (2*r)) := by
    have hβ0 : 0 ≤ β ^ (2*r) := (even_two_mul r).pow_nonneg _
    have hD : 0 ≤ if E ξ then D ξ ^ (2*r) else 0 := by
      split_ifs
      · exact (even_two_mul r).pow_nonneg _
      · exact le_rfl
    by_cases hg : E ξ ∧ (∀ x, |q x ω - P.cond q μ K (fun _ => q x) ξ| ≤ η) ∧ ∀ i, |X i ω| ≤ κ
    · rw [good, ite_eq_left hg, ite_eq_left hg.1, one_mul]
      have h2 : |read q v ω - P.cond q μ K (fun _ => read q v) ξ| ≤ β := by
        rw [cond_read hq', read, ← Finset.sum_sub_distrib]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans ?_ hβ)
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_le_sum fun x _ => ?_
        rw [← mul_sub, abs_mul]
        exact mul_le_mul (hv x) (hg.2.1 x) (abs_nonneg _) ((abs_nonneg _).trans (hv x))
      have h3 := even_pow_add_le (x := D ξ) h2 r
      rwa [show D ξ + (read q v ω - P.cond q μ K (fun _ => read q v) ξ) = read q v ω - c by
        simp only [D]; ring] at h3
    · rw [good, ite_eq_right hg, zero_mul]
      positivity
  have hg (ξ : Record K) : Integrable (fun ω => good P q μ E η X κ ξ ω *
      (read q v ω - c) ^ (2*r)) μ :=
    hZ.integrable.bdd_mul (c := 1) (good_measurable hq hX ξ).aestronglyMeasurable
      (ae_of_all _ fun ω => by
        rw [Real.norm_of_nonneg (good_mem ξ ω).1]
        exact (good_mem ξ ω).2)
  refine (P.cond_mono hq' hg (fun ξ => integrable_const _) h1).trans ?_
  rw [P.cond_smul, P.cond_add hq' (fun _ => integrable_const _) (fun _ => integrable_const _),
    P.cond_const hq', total_record hq' fun ξ => D ξ ^ (2*r)]
  refine mul_le_mul_of_nonneg_left (add_le_add_left (le_trans (le_of_eq ?_)
    (h.moment θ hθ v hv r hr hrn)) _) (by positivity)
  exact Finset.sum_congr (by congr) fun _ _ => rfl

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Screen
end
