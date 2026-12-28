module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Ball.Integral
import NonzeroQFT.AngularVolume

/-! Kelvin inversion of compact magnetic tests. The moment formula for
overlapping tests allows inversion off the diagonals almost everywhere,
including when several insertions use the same test. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Transformation.Kelvin

open Critical Critical.Interaction FirstZero.Ball MeasureTheory QFTInfra.Foundation
open UniqueCFT.Kelvin (Good positions)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (ae_injective_config)

private theorem zero_of_good {f : RealTest} (hf : Good f) : f 0 = 0 :=
  not_not.mp fun h => hf.2 (subset_tsupport _ h)

/-- The Kelvin test has compact support away from the pole for every real exponent. -/
theorem exists_test (Δ : ℝ) (f : RealTest) (hf : HasCompactSupport ⇑f)
    (h0 : 0 ∉ tsupport ⇑f) :
    ∃ g : RealTest, HasCompactSupport ⇑g ∧ 0 ∉ tsupport ⇑g ∧ g 0 = 0 ∧
      ∀ x : Point 2, x ≠ 0 → g x = radius x ^ (2 * Δ - 6) * f ((radius x ^ 2)⁻¹ • x) := by
  have hg := UniqueCFT.Kelvin.test_good Δ f ⟨hf, h0⟩
  exact ⟨_, hg.1, hg.2, zero_of_good hg, fun x _ => UniqueCFT.Kelvin.test_apply Δ f _ x⟩

variable {μ : FieldLaw 2} {K : Kernel 2} {Δ : ℝ}
    (hK : Conformal K Δ)
    (hM : ∀ n l (f : Fin n → RealTest), (∀ i, HasCompactSupport ⇑(f i)) →
      RealWord μ l f = integrate (K n l) f)

include hK hM

/-- Any linear extension of the Kelvin action preserves each real component word
on compact tests avoiding the pole. -/
theorem realWord_eq {T : RealTest →ₗ[ℝ] RealTest} (ht : Acts Δ T)
    {n : ℕ} (l : Fin n → Fin 2) (f : Fin n → RealTest) (hf : ∀ i, Good (f i)) :
    RealWord μ l f = RealWord μ l (T ∘ f) := by
  rw [hM n l f (fun i => (hf i).1), hM n l (T ∘ f) (fun i => (ht.good (hf i)).1),
    ht.integrate_pull _ f hf]
  apply integral_congr_ae
  filter_upwards [ae_injective_config n] with x hi
  by_cases h : ∏ i, f i (x i) = 0
  · rw [h, mul_zero, mul_zero]
  have hx : Away x := fun i => (hf i).nonzero
    (subset_tsupport _ (Finset.prod_ne_zero_iff.mp h i (Finset.mem_univ _)))
  have he : K n l (positions x) = FirstZero.Ball.weight Δ x * K n l x :=
    (hK n l x hi).2 hx
  rw [pull, he, ← mul_assoc, weight_cancel Δ hx, one_mul]

/-- The pointwise inversion formula suffices to identify the transformed moments.
Compact support of the transformed family follows from the formula. -/
theorem mixedMoment_eq {n : ℕ} (l : Fin n → Fin 2) (f g : Fin n → RealTest)
    (hf : ∀ i, HasCompactSupport ⇑(f i)) (h0 : ∀ i, 0 ∉ tsupport ⇑(f i))
    (hg : ∀ i, g i 0 = 0 ∧ ∀ x : Point 2, x ≠ 0 →
      g i x = radius x ^ (2 * Δ - 6) * f i ((radius x ^ 2)⁻¹ • x)) :
    mixedMoment μ (fun i => componentTest (l i) (f i)) =
      mixedMoment μ (fun i => componentTest (l i) (g i)) := by
  obtain ⟨T, ht⟩ := exists_action Δ
  have hgood (i) : Good (f i) := ⟨hf i, h0 i⟩
  have he : g = T ∘ f := by
    funext i
    apply SchwartzMap.ext
    intro x
    by_cases hx : x = 0
    · subst x
      exact (hg i).1.trans (zero_of_good (ht.good (hgood i))).symm
    exact ((hg i).2 x hx).trans (ht _ (hgood i) x).symm
  rw [he]
  exact realWord_eq hK hM ht l f hgood

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Transformation.Kelvin
