module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Root.Power
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Root.Scale

/-! Pinning the exterior of the root cube fixes any exterior test.
The doubled moment is needed only for the spin at the root. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Root

open StatisticalMechanics StatisticalMechanics.PhaseDiagram MeasureTheory
open NonGaussian (betaChi boxSum)
open NonGaussian.Threshold (betaChi_pos)
open NonGaussian.Bridge (freeGraph)
open NonGaussian.Bridge.Prediction (coord coord_cont)
open StatisticalMechanics.LayerBridge.Capacity (splice)
open Equator.Window.Bridge Equator.Window.Prediction

theorem mixed {μ : ProbabilityMeasure (SpinConfiguration 2)}
    (hμ : IsFreeBoundaryState betaChi μ) (ht : Current.BoundedTwist)
    {n : ℕ} (hn : 0 < n) (he : Even n) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (R : ℕ) {Λ : Finset Site} {ι : Type} [Fintype ι]
      {E : ℝ} (Y : Channel ↥Λ ι) (S : Finset ↥Λ) (i : Fin 2) (x : ↥Λ)
      (F : (↥Λ → Spin 2) → ℝ),
      move x.val (box (R+1)) ⊆ Λ → (∀ z ∈ S, z.val ∉ move x.val (box R)) →
      Continuous F → (∀ σ, |F σ| ≤ 1) →
      DependsOn F {z : ↥Λ | z.val ∉ move x.val (box R)} →
      (∀ k, 0 ≤ Y.amp k) → (∀ k, Y.price k ≤ E/boxSum μ R) →
      Y.covariancePower (freeGraph betaChi_pos.le Λ) S (coord i x) F n ≤
        (K * Real.sqrt (1+|E|) * Equator.Window.Prediction.magnetic μ R)^n := by
  obtain ⟨K,hK,h⟩ := estimate hμ ht (Nat.mul_pos hn (by decide)) (he.mul_right 2)
  refine ⟨2*K,one_le_mul_of_one_le_of_one_le (by norm_num) hK,
    fun R Λ ι _ E Y S i x F hx hS hc hF hsupport hY hE => ?_⟩
  let D : Finset ↥Λ := Finset.univ.filter fun z => z.val ∉ move x.val (box R)
  let g := freeGraph betaChi_pos.le Λ
  let P := K * Real.sqrt (1+|E|) * Equator.Window.Prediction.magnetic μ R
  have hD : S ⊆ D := fun z hz => Finset.mem_filter.mpr ⟨Finset.mem_univ _,hS z hz⟩
  have hread (η ξ : ↥Λ → Spin 2) : F (splice D η ξ) = F ξ := by
    apply hsupport
    intro z hz
    have hm : z ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hz⟩
    simp [splice, hm]
  have hfactor (z : (↥Λ → Spin 2) × (ι → ℝ)) :
      Y.value g D (fun σ => coord i x σ * F σ) z =
        Y.value g D (coord i x) z * Y.value g D F z := by
    simp only [Channel.value, Channel.forecast, hread, integral_mul_const,
      integral_const, probReal_univ, one_smul]
  have hG : Y.estimate g D F (n*2) ≤ (1:ℝ)^2 := by
    unfold Channel.estimate
    have hm := Y.value_integrable g D hc hF (n*2)
    have hi : Integrable (fun _ => (1:ℝ)) (Y.joint g D).toMeasure := integrable_const _
    refine (integral_mono hm hi fun z => ?_).trans_eq ?_
    · have hb := Y.forecast_bound g D z.1 z.2 hF
      exact (le_abs_self _).trans (by
        rw [abs_pow]
        exact pow_le_one₀ (abs_nonneg _) hb)
    · rw [integral_const, probReal_univ, one_smul, one_pow]
  have hP : 0 ≤ P := mul_nonneg
    (mul_nonneg (zero_le_one.trans hK) (Real.sqrt_nonneg _)) (magnetic_pos hμ _).le
  have hp : Y.estimate g D (coord i x) (n*2) ≤ (P^n)^2 := by
    rw [← pow_mul]
    exact h R Y D i x hx (fun _ hz => (Finset.mem_filter.mp hz).2) hY hE
  have hm := Y.covariancePower_of_factor g S hD hn he (coord_cont i x) hc
    (Channel.coord_bound i x) hF hfactor (pow_nonneg hP _) zero_le_one hp hG
  simpa only [mul_one, ← mul_pow, P, mul_assoc] using hm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Root
end
