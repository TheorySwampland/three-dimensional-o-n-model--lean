module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Product.Reset.Positive
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import Mathlib.Probability.Kernel.Composition.Prod
import Mathlib.Probability.Kernel.MeasurableIntegral

/-! The reset vector has global second moment at most one. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Product.Reset

open MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory

variable {A B C : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]

theorem norm_fiber (ν : Measure C) (μ : Kernel C A) (η : Kernel C B)
    [IsProbabilityMeasure ν] [IsMarkovKernel μ] [IsMarkovKernel η]
    (r : C → A → ℝ) (k : C → A → B → ℝ)
    (hrm : Measurable (fun z : C × A => r z.1 z.2))
    (hkm : Measurable (fun z : C × A × B => k z.1 z.2.1 z.2.2))
    (hr : ∀ᵐ c ∂ν, MemLp (r c) 2 (μ c) ∧
      (∀ᵐ a ∂μ c, 0 < r c a) ∧ (∫ a, (r c a) ^ 2 ∂μ c) ≤ 1)
    (hk : ∀ᵐ c ∂ν, ∀ᵐ b ∂η c, MemLp (fun a => k c a b) 2 (μ c) ∧
      (∀ᵐ a ∂μ c, 0 ≤ k c a b) ∧ (∫ a, (k c a b) ^ 2 ∂μ c) = 1) :
    let F (z : C × B × A) := r z.1 z.2.2 * ∫ u, r z.1 u * k z.1 u z.2.1 ∂μ z.1
    let ρ := ν.compProd (η ×ₖ μ)
    MemLp F 2 ρ ∧ (∫ z, (F z) ^ 2 ∂ρ) ≤ 1 := by
  intro F ρ
  let overlap (z : C × B) := ∫ a, r z.1 a * k z.1 a z.2 ∂μ z.1
  have hm : Measurable overlap := by
    have hm' : Measurable (fun z : (C × B) × A => r z.1.1 z.2 * k z.1.1 z.2 z.1.2) :=
      (hrm.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).mul
        (hkm.comp ((measurable_fst.comp measurable_fst).prodMk
          (measurable_snd.prodMk (measurable_snd.comp measurable_fst))))
    exact (hm'.stronglyMeasurable.integral_kernel_prod_right' (κ := μ.prodMkRight B)).measurable
  have hF : Measurable F :=
    (hrm.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))).mul
      (hm.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))
  let G (z : C × B × A) := ENNReal.ofReal ((F z) ^ 2)
  have hG : Measurable G := (hF.pow_const 2).ennreal_ofReal
  have hlin : (∫⁻ z, G z ∂ρ) ≤ 1 := by
    change (∫⁻ z, G z ∂ν.compProd (η ×ₖ μ)) ≤ 1
    rw [Measure.lintegral_compProd hG]
    calc
      _ ≤ ∫⁻ _, (1 : ℝ≥0∞) ∂ν := by
        apply lintegral_mono_ae
        filter_upwards [hr, hk] with c ⟨hrc, hpc, hrcsq⟩ hkc
        have hGc : Measurable (fun b : B × A => G (c,b)) := hG.comp measurable_prodMk_left
        rw [Kernel.lintegral_prod η μ c hGc]
        have hri := (memLp_two_iff_integrable_sq hrc.aestronglyMeasurable).mp hrc
        have hrlin : (∫⁻ a, ENNReal.ofReal ((r c a) ^ 2) ∂μ c) ≤ 1 := by
          rw [← ofReal_integral_eq_lintegral_ofReal hri (.of_forall fun _ => sq_nonneg _)]
          exact ENNReal.ofReal_le_one.mpr hrcsq
        calc
          _ ≤ ∫⁻ _, (1 : ℝ≥0∞) ∂η c := by
            apply lintegral_mono_ae
            filter_upwards [hkc] with b ⟨hkb, hnb, hbsq⟩
            have hpn : ∀ᵐ a ∂μ c, 0 ≤ r c a := hpc.mono fun _ h => h.le
            have hn : 0 ≤ overlap (c,b) := by
              apply integral_nonneg_of_ae
              filter_upwards [hpn, hnb] with a hp hn using mul_nonneg hp hn
            have hb : overlap (c,b) ≤ 1 := by
              have h := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two hpn hnb
                (by simpa using hrc) (by simpa using hkb)
              simp only [Real.rpow_two, ← Real.sqrt_eq_rpow, hbsq, Real.sqrt_one, mul_one] at h
              exact h.trans ((Real.sqrt_le_sqrt hrcsq).trans_eq Real.sqrt_one)
            refine (lintegral_mono fun a => ENNReal.ofReal_le_ofReal ?_).trans hrlin
            change (r c a * overlap (c,b)) ^ 2 ≤ (r c a) ^ 2
            rw [mul_pow]
            exact mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ hn hb)
          _ = 1 := by simp
      _ = 1 := by simp
  have hnon : ∀ᵐ z ∂ρ, 0 ≤ (F z) ^ 2 := .of_forall fun _ => sq_nonneg _
  have hi : Integrable (fun z => (F z) ^ 2) ρ :=
    ⟨(hF.pow_const 2).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal hnon).mpr (hlin.trans_lt ENNReal.one_lt_top)⟩
  refine ⟨(memLp_two_iff_integrable_sq hF.aestronglyMeasurable).mpr hi, ?_⟩
  apply ENNReal.ofReal_le_one.mp
  rw [ofReal_integral_eq_lintegral_ofReal hi hnon]
  exact hlin

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Product.Reset
