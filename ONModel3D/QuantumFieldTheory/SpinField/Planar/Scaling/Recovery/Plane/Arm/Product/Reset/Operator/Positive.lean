module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Product.Reset.Operator
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Product.Reset.Positive

/-! Each reset of a nonnegative root with the true marginal on the opposite
side is strictly positive. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Product.Reset

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory

private theorem fiber_pos {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] (β : Measure S)
    [IsProbabilityMeasure β] (κ : Kernel S A) [IsMarkovKernel κ] {w k : S → A → ℝ}
    (hw : ∀ s, Measurable (w s)) (hw₀ : ∀ s a, 0 < w s a) (hw₁ : ∀ s a, w s a ≤ 1)
    (hk : Measurable fun y : S × A => k y.1 y.2) (hk₀ : ∀ s a, 0 ≤ k s a)
    (hfin : ∫⁻ s, ∫⁻ a, ENNReal.ofReal (k s a ^ 2) ∂κ s ∂β ≠ ∞)
    (hmass : ∀ N, MeasurableSet N → ∫⁻ s in N, ∫⁻ a, ENNReal.ofReal (k s a ^ 2) ∂κ s ∂β = β N) :
    ∀ᵐ s ∂β, 0 < ∫ a, w s a * k s a ∂κ s := by
  let Φ (s : S) := ∫⁻ a, ENNReal.ofReal (k s a ^ 2) ∂κ s
  have hΦ : Measurable Φ := (hk.pow_const 2).ennreal_ofReal.lintegral_kernel_prod_right'
  have hN : MeasurableSet {s | Φ s = 0} := hΦ (measurableSet_singleton 0)
  have hz : β {s | Φ s = 0} = 0 := by
    rw [← hmass _ hN]
    exact (setLIntegral_congr_fun hN fun s hs => hs).trans lintegral_zero
  filter_upwards [ae_lt_top hΦ hfin, measure_eq_zero_iff_ae_notMem.mp hz] with s h₁ h₂
  have hks : Measurable (k s) := hk.comp measurable_prodMk_left
  have hL : MemLp (k s) 2 (κ s) := by
    refine (memLp_two_iff_integrable_sq hks.aestronglyMeasurable).mpr ⟨(hks.pow_const 2).aestronglyMeasurable, ?_⟩
    exact (hasFiniteIntegral_iff_ofReal (.of_forall fun _ => sq_nonneg _)).mpr h₁
  have hint : 0 < ∫ a, k s a ^ 2 ∂κ s := by
    rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ => sq_nonneg _) (hks.pow_const 2).aestronglyMeasurable]
    exact ENNReal.toReal_pos h₂ h₁.ne
  exact positive (MemLp.of_bound (hw s).aestronglyMeasurable 1 (.of_forall fun a => by
    rw [Real.norm_eq_abs, abs_of_pos (hw₀ s a)]; exact hw₁ s a)) hL (.of_forall (hw₀ s))
    (.of_forall (hk₀ s)) hint

namespace Table

variable {C A B : Type*} [MeasurableSpace C] [MeasurableSpace A] [MeasurableSpace B]
    (D : Table C A B) {k : C × A × B → ℝ} (hk : Measurable k) (hk₀ : ∀ z, 0 ≤ k z)
    (hfin : ∫⁻ z, ENNReal.ofReal (k z ^ 2) ∂D.law ≠ ∞)

include hk hk₀ hfin in
theorem left_pos (hmass : ∀ N : Set (C × B), MeasurableSet N →
      ∫⁻ z in (fun z : C × A × B => (z.1, z.2.2)) ⁻¹' N, ENNReal.ofReal (k z ^ 2) ∂D.law =
        (D.ρ.compProd D.ν) N) :
    ∀ᵐ z ∂D.law, 0 < (D.left (fun z => (k z : ℂ)) z).re ∧ (D.left (fun z => (k z : ℂ)) z).im = 0 := by
  have hkm : Measurable fun z : C × A × B => ENNReal.ofReal (k z ^ 2) := (hk.pow_const 2).ennreal_ofReal
  have hj : Measurable fun y : (C × B) × A => (y.1.1, y.2, y.1.2) :=
    measurable_fst.fst.prodMk (measurable_snd.prodMk measurable_fst.snd)
  have h := fiber_pos (D.ρ.compProd D.ν) (D.μ.prodMkRight B) (w := fun y a => D.r y.1 a)
    (k := fun y a => k (y.1, a, y.2)) (fun y => D.measurable_r.comp measurable_prodMk_left)
    (fun _ _ => D.r_pos _ _) (fun _ _ => D.r_le _ _) (hk.comp hj) (fun _ _ => hk₀ _)
    (by rw [D.lintegral_left hkm] at hfin; exact hfin) fun N hN => by
      rw [← hmass N hN, ← lintegral_indicator (D.base_left.measurable hN),
        D.lintegral_left (hkm.indicator (D.base_left.measurable hN)), ← lintegral_indicator hN]
      refine lintegral_congr fun y => ?_
      by_cases hy : y ∈ N
      · rw [Set.indicator_of_mem hy]
        refine lintegral_congr fun a => ?_
        have hm : (y.1, a, y.2) ∈ (fun z : C × A × B => (z.1, z.2.2)) ⁻¹' N := hy
        rw [Set.indicator_of_mem hm]
      · rw [Set.indicator_of_notMem hy]
        exact (lintegral_zero.symm.trans (lintegral_congr fun a =>
          (Set.indicator_of_notMem (show (y.1, a, y.2) ∉ (fun z : C × A × B => (z.1, z.2.2)) ⁻¹' N from hy) _).symm))
  filter_upwards [D.base_left.quasiMeasurePreserving.ae h] with z hz
  have he : D.left (fun z => (k z : ℂ)) z =
      ((D.r z.1 z.2.1 * ∫ a, D.r z.1 a * k (z.1, a, z.2.2) ∂D.μ z.1 : ℝ) : ℂ) := by
    rw [left, Complex.ofReal_mul, ← integral_complex_ofReal]
    simp only [Complex.ofReal_mul]
  rw [he, Complex.ofReal_re, Complex.ofReal_im]
  exact ⟨mul_pos (D.r_pos _ _) hz, rfl⟩

include hk hk₀ hfin in
theorem right_pos (hmass : ∀ N : Set (C × A), MeasurableSet N →
      ∫⁻ z in (fun z : C × A × B => (z.1, z.2.1)) ⁻¹' N, ENNReal.ofReal (k z ^ 2) ∂D.law =
        (D.ρ.compProd D.μ) N) :
    ∀ᵐ z ∂D.law, 0 < (D.right (fun z => (k z : ℂ)) z).re ∧ (D.right (fun z => (k z : ℂ)) z).im = 0 := by
  have hkm : Measurable fun z : C × A × B => ENNReal.ofReal (k z ^ 2) := (hk.pow_const 2).ennreal_ofReal
  have hj : Measurable fun y : (C × A) × B => (y.1.1, y.1.2, y.2) :=
    measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd)
  have h := fiber_pos (D.ρ.compProd D.μ) (D.ν.prodMkRight A) (w := fun y b => D.s y.1 b)
    (k := fun y b => k (y.1, y.2, b)) (fun y => D.measurable_s.comp measurable_prodMk_left)
    (fun _ _ => D.s_pos _ _) (fun _ _ => D.s_le _ _) (hk.comp hj) (fun _ _ => hk₀ _)
    (by rw [D.lintegral_right hkm] at hfin; exact hfin) fun N hN => by
      rw [← hmass N hN, ← lintegral_indicator (D.base_right.measurable hN),
        D.lintegral_right (hkm.indicator (D.base_right.measurable hN)), ← lintegral_indicator hN]
      refine lintegral_congr fun y => ?_
      by_cases hy : y ∈ N
      · rw [Set.indicator_of_mem hy]
        refine lintegral_congr fun b => ?_
        have hm : (y.1, y.2, b) ∈ (fun z : C × A × B => (z.1, z.2.1)) ⁻¹' N := hy
        rw [Set.indicator_of_mem hm]
      · rw [Set.indicator_of_notMem hy]
        exact (lintegral_zero.symm.trans (lintegral_congr fun b =>
          (Set.indicator_of_notMem (show (y.1, y.2, b) ∉ (fun z : C × A × B => (z.1, z.2.1)) ⁻¹' N from hy) _).symm))
  filter_upwards [D.base_right.quasiMeasurePreserving.ae h] with z hz
  have he : D.right (fun z => (k z : ℂ)) z =
      ((D.s z.1 z.2.2 * ∫ b, D.s z.1 b * k (z.1, z.2.1, b) ∂D.ν z.1 : ℝ) : ℂ) := by
    rw [right, Complex.ofReal_mul, ← integral_complex_ofReal]
    simp only [Complex.ofReal_mul]
  rw [he, Complex.ofReal_re, Complex.ofReal_im]
  exact ⟨mul_pos (D.s_pos _ _) hz, rfl⟩

end Table

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Product.Reset
end
