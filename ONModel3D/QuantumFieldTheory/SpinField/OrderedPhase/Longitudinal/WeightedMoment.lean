module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.WeightedSource
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.BlockSample
public import ONModel3D.StatisticalMechanics.PhaseDiagram.PolynomialField.Vector
import Mathlib.Tactic.Positivity

/-! Second and fourth moments of weighted samples in longitudinal-zero/proof.md,
line 33, and longitudinal-zero/sparse.md, lines 10–17. The source is scaled
before applying the centered exponential bound. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.Sparse

open MeasureTheory
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)} {F : Spin N → ℝ}

theorem weightedSample_eq_center {I : Type} [Fintype I] (ht : IsTranslationInvariant ν)
    (hF : Continuous F) (x : I → Site) (w : I → ℝ) (R : ℝ) :
    weightedSample ν F x w R =
      PolynomialField.center ν (oneReading F) ((R ^ (-(5 : ℝ)/2)) • weightedSource x w) := by
  have hmean (y : Site) :
      (∫ τ, F (τ y) ∂ν.toMeasure) = ∫ τ, F (τ 0) ∂ν.toMeasure := by
    have hc : Continuous (fun τ : SpinConfiguration N => F (τ 0)) := hF.comp (continuous_apply 0)
    have he := integral_map (ht y).aemeasurable hc.aestronglyMeasurable
    rw [(ht y).map_eq] at he
    simpa only [add_zero] using he.symm
  have hi (i : I) : Integrable (fun τ => w i * F (τ (x i))) ν.toMeasure :=
    (continuous_const.mul (hF.comp (continuous_apply (x i)))).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  funext σ
  simp only [weightedSample, PolynomialField.center, PolynomialField.evaluate_smul,
    evaluate_weightedSource, integral_const_mul, integral_finsetSum _ (fun i _ => hi i),
    hmean, mul_sub, Finset.sum_sub_distrib]

theorem exists_weighted_moments (he : IsErgodicGibbsState β ν) (hβ : 0 < β)
    (hF : PolynomialField.IsPolynomial F) :
    ∃ C : ℝ, 0 < C ∧ ∀ {I : Type} [Fintype I] (x : I → Site) (w : I → ℝ)
      (S : Finset I) (R D : ℝ), Function.Injective x → (∀ i, |w i| ≤ 1) →
      (∀ i, i ∉ S → w i = 0) → 1 ≤ R → 0 ≤ D → (S.card : ℝ) ≤ D * R^3 →
      (∫ σ, weightedSample ν F x w R σ ^ 2 ∂ν.toMeasure) ≤ C * (D^2 + D) ∧
      (∫ σ, weightedSample ν F x w R σ ^ 4 ∂ν.toMeasure) ≤ C * (D^2 + D)^2 := by
  have hp (j : Fin (1 : ℕ+)) : PolynomialField.IsPolynomial (fun v => oneReading F v j) := by
    refine hF.congr fun v => ?_
    have hj : j = 0 := Fin.eq_zero j
    rw [hj, oneReading, EuclideanSpace.single, PiLp.single_eq_same]
  obtain ⟨L,hL,h⟩ := PolynomialField.exists_centered_bound (Q := oneReading F) hβ hp
  obtain ⟨G,_,hg⟩ := exists_weighted_green_bound
  let K := ((2*2).factorial : ℝ) * Real.exp (1/2)
  let C := max 1 (max (L*G) (K*(L*G)^2))
  have hc : L*G ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hc' : K*(L*G)^2 ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨C,zero_lt_one.trans_le (le_max_left _ _),?_⟩
  intro I _ x w S R D hx hw hs hR hD hcard
  let f := (R ^ (-(5 : ℝ)/2)) • weightedSource x w
  have hb : L * Infrared.greenForm f ≤ L * G * (D^2 + D) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hg x w S R D hx hw hs hR hD hcard) hL
  have hQ := continuous_oneReading hF.continuous
  rw [weightedSample_eq_center he.2.1 hF.continuous]
  constructor
  · exact ((h ν he).second_moment hL hQ f).trans
      (hb.trans (mul_le_mul_of_nonneg_right hc (by positivity)))
  · refine ((h ν he).even_moment hL hQ f 2).trans ?_
    have hk : 0 ≤ K := mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le
    refine (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (mul_nonneg hL (Infrared.greenForm_nonneg f)) hb 2) hk).trans ?_
    rw [mul_pow, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hc' (sq_nonneg _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.Sparse
end
