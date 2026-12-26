module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Price.Input
import Mathlib.Tactic

/-! Removal of at most two forced Gaussian observations from the main price.
Using the zero mean as reference makes the density on the retained sites
cancel exactly under the Gaussian extension estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Price

open MeasureTheory Noise

variable {T Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} {S R : Finset T}
  {Y : Ω → T → ℝ} {B G D F : Ω → ℝ} {d : T → Ω → ℝ} {C L p h t : ℝ}

open Finset
variable [DecidableEq T]

variable [Fintype T]

theorem compare_mix (h : S ⊆ R) (hc : (R \ S).card ≤ 2) (hY : Measurable Y)
    (hu : ∀ σ k, |Y σ k| ≤ 1) (hf : Integrable F ν) (hF : ∀ σ, 0 ≤ F σ) (x : R → ℝ) :
    base h x * mix S ν Y F (project h x) ≤ Real.exp (extra S R x+1) * mix R ν Y F x ∧
    mix R ν Y F x ≤ base h x * Real.exp (extra S R x+1) * mix S ν Y F (project h x) := by
  have hs := integrable_weight S hY hf (project h x)
  have hr := integrable_weight R hY hf x
  simp only [mix, ← integral_const_mul]
  refine ⟨integral_mono (hs.const_mul _) (hr.const_mul _) (fun σ => ?_),
    integral_mono hr (hs.const_mul _) (fun σ => ?_)⟩
  · simp only [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (compare_phi h hc (hu σ) x).1 (hF σ)
  simp only [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (compare_phi h hc (hu σ) x).2 (hF σ)

theorem compare_integrand (h : S ⊆ R) (hc : (R \ S).card ≤ 2) (hY : Measurable Y)
    (hu : ∀ σ k, |Y σ k| ≤ 1) (ht : 0 < t)
    (hb : Integrable B ν) (hB : ∀ σ, 0 ≤ B σ) (hf : Integrable F ν) (hF : ∀ σ, 0 ≤ F σ)
    (i j : R) (hi : (i:T) ∉ S) (hj : (j:T) ∉ S) (x : R → ℝ) :
    integrand R ν Y t B F i j x ≤ phi R 0 x * Real.exp (7*(1+extra S R x)) *
      (J t (mix S ν Y B (project h x)) (mix S ν Y F (project h x)) /
        phi S 0 (project h x)) := by
  have hq := Real.one_le_exp_iff.mpr (add_nonneg (extra_nonneg S x) zero_le_one)
  have hu₁ := (compare_mix h hc hY hu hb hB x).1
  have hu₂ := (compare_mix h hc hY hu hf hF x).2
  have ha := mix_nonneg S ν Y hB (project h x)
  have hb' := mix_nonneg S ν Y hF (project h x)
  have hv := J_compare ht (base_pos h x) hq ha hb' (mix_nonneg _ _ _ hB x)
    (mix_nonneg _ _ _ hF x) hu₁ hu₂
  refine (mul_le_mul_of_nonneg_left hv (mark_pos i j x).le).trans ?_
  have hx := mul_le_mul_of_nonneg_right (mark_le i j hi hj x)
    (mul_nonneg (base_pos h x).le (J_nonneg ht ha hb'))
  refine le_trans ?_ (le_trans hx ?_)
  · exact le_of_eq (by ring)
  exact le_of_eq (by unfold base; ring)

theorem remove [SFinite ν] (h : S ⊆ R) (hc : (R \ S).card ≤ 2) (hY : Measurable Y)
    (hu : ∀ σ k, |Y σ k| ≤ 1) (ht : 0 < t)
    (hb : Integrable B ν) (hB : ∀ σ, 0 ≤ B σ) (hf : Integrable F ν) (hF : ∀ σ, 0 ≤ F σ)
    (i j : R) (hi : (i:T) ∉ S) (hj : (j:T) ∉ S) :
    (∫ x, integrand R ν Y t B F i j x) ≤
      factor * ∫ x, J t (mix S ν Y B x) (mix S ν Y F x) := by
  let g (x : S → ℝ) := J t (mix S ν Y B x) (mix S ν Y F x) / phi S 0 x
  have hg (x) : 0 ≤ g x := div_nonneg
    (J_nonneg ht (mix_nonneg _ _ _ hB x) (mix_nonneg _ _ _ hF x)) (phi_nonneg _ _ _)
  have he (x) : phi S 0 x * g x = J t (mix S ν Y B x) (mix S ν Y F x) :=
    mul_div_cancel₀ _ (phi_pos _ _ _).ne'
  have hint : Integrable (fun x => phi S 0 x * g x) := by
    simp only [he]
    exact integrable_J_mix S hY ht hb hf hB (mix_nonneg _ _ _ hF)
  obtain ⟨hg',hle⟩ := extend_offset 7 1 h hc (Y := (0:T → ℝ)) (by simp) hg hint
  simp only [he, mul_one] at hle
  exact (integral_mono (integrable_integrand_of_measurable hY hu ht hb hB hf
    (mix_nonneg _ _ _ hF) i j) hg' (compare_integrand h hc hY hu ht hb hB hf hF i j hi hj)).trans hle

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Price
end
