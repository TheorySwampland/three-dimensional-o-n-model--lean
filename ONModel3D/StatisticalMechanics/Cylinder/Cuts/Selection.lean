module

public import ONModel3D.StatisticalMechanics.Cylinder.Cuts.Average
public import ONModel3D.StatisticalMechanics.Cylinder.Cuts.Count
import Mathlib.Tactic

/-! Choose a sample controlling two nonnegative readings. For Laplace
noise, the first reading is the sum of the coordinate exponential moments. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Cuts

open MeasureTheory
open Stiffness.Cut.Random

theorem select_both {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {P : Ω → Prop} (hP : ∀ᵐ x ∂μ, P x) {f g : Ω → ℝ} {J F G : ℝ}
    (hμ : μ.real Set.univ = J) (hJ : 0 < J) (hF : 0 < F) (hG : 0 < G)
    (hf : Integrable f μ) (hg : Integrable g μ)
    (hnf : ∀ x, 0 ≤ f x) (hng : ∀ x, 0 ≤ g x)
    (hu : (∫ x, f x ∂μ) ≤ F) (hv : (∫ x, g x ∂μ) ≤ G) :
    ∃ x, P x ∧ J * f x ≤ 4 * F ∧ J * g x ≤ 4 * G := by
  by_contra! h
  have he : ∀ᵐ x ∂μ, 4 * F * G ≤ G * (J * f x) + F * (J * g x) := by
    filter_upwards [hP] with x hx
    rcases le_or_gt (J * f x) (4 * F) with hfx | hfx
    · have h1 := mul_le_mul_of_nonneg_left (h x hx hfx).le hF.le
      have h2 := mul_nonneg hG.le (mul_nonneg hJ.le (hnf x))
      linarith only [h1, h2]
    · have h1 := mul_le_mul_of_nonneg_left hfx.le hG.le
      have h2 := mul_nonneg hF.le (mul_nonneg hJ.le (hng x))
      linarith only [h1, h2]
  have h₁ := (hf.const_mul J).const_mul G
  have h₂ := (hg.const_mul J).const_mul F
  have ht := integral_mono_ae (integrable_const _) (h₁.add h₂) he
  erw [integral_const, hμ, smul_eq_mul, integral_add h₁ h₂] at ht
  simp only [integral_const_mul] at ht
  have hu' := mul_le_mul_of_nonneg_left hu (mul_nonneg hJ.le hG.le)
  have hv' := mul_le_mul_of_nonneg_left hv (mul_nonneg hJ.le hF.le)
  linarith only [hu', hv', ht, mul_pos hJ (mul_pos hF hG)]

theorem select_noise {ι : Type} [Fintype ι] [Nonempty ι] {r G : ℝ} (hr : 0 < r)
    (htrunc : 8 * (Fintype.card ι : ℝ) ≤ Real.exp (r / 2))
    {g : (ι → ℝ) → ℝ} (hG : 0 < G) (hg : Integrable g (noise (fun _ => r)))
    (hng : ∀ ξ, 0 ≤ g ξ) (hv : (∫ ξ, g ξ ∂noise (fun _ => r)) ≤ G) :
    ∃ ξ, (∀ j, |ξ j| ≤ r^2) ∧ g ξ ≤ 4 * G := by
  let μ := noise (fun _ : ι => r)
  have hs : ∀ _ : ι, 0 < r := fun _ => hr
  have hμ : IsProbabilityMeasure μ := isProbabilityMeasure_noise (s := fun _ => r) hs
  let f (ξ : ι → ℝ) := ∑ j, Real.exp (|ξ j| / (2*r))
  have hi (j : ι) : Integrable (fun ξ : ι → ℝ => Real.exp (|ξ j| / (2*r))) μ :=
    integrable_exp_noise (s := fun _ => r) hs j
  have hf : Integrable f μ := integrable_finsetSum _ fun j _ => hi j
  have hn (ξ) : 0 ≤ f ξ := Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le
  have hu : (∫ ξ, f ξ ∂μ) ≤ 2 * Fintype.card ι := by
    unfold f
    rw [integral_finsetSum _ fun j _ => hi j]
    simp only [μ, integral_exp_noise (s := fun _ => r) hs, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
    exact (mul_comm _ _).le
  obtain ⟨ξ, -, h₁, h₂⟩ := select_both (μ := μ) (P := fun _ => True) (ae_of_all _ fun _ => trivial)
    probReal_univ one_pos (by positivity : 0 < 2 * (Fintype.card ι : ℝ)) hG hf hg hn hng hu hv
  refine ⟨ξ, fun j => ?_, by simpa only [one_mul] using h₂⟩
  have hc : Real.exp (|ξ j| / (2*r)) ≤ f ξ := Finset.single_le_sum
    (f := fun j => Real.exp (|ξ j| / (2*r))) (fun _ _ => (Real.exp_pos _).le) (Finset.mem_univ j)
  have hh := Real.exp_le_exp.mp (hc.trans (show f ξ ≤ Real.exp (r/2) by linarith only [h₁, htrunc]))
  rw [div_le_iff₀ (by positivity : 0 < 2*r)] at hh
  linarith only [hh]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Cuts
end
