module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Definition
public import QFTModel.Ising3D.QuantumFieldTheory.Definition
import IsingI.OrderedTests
import IsingI.Boundary
import IsingI.WickFour
import Mathlib.Tactic.FinCases

/-!
# Ordered Euclidean tests of a component of the joint field

The two kernels are taken from the same joint Wick pair. On ordered supports
the Euclidean tests are flat on every diagonal. Boundary uniqueness and the
three ordered pairings from `IsingI.WickFour` then apply without any assumption
on the mass of the two-point function at coincidence.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Wick

open MeasureTheory QFTInfra.Foundation QFTInfra.Foundation.Tube
open QFTInfra.OsterwalderSchraderAxiom QFTInfra.WightmanAxiom QFTInfra.WickRotationReconstruction
open Critical
open QFTModel.Ising3D (centeredFourthCumulant wickSum)
open QFTModel.Ising3D.QuantumFieldTheory (HasNonzeroTruncatedFourPoint)
open IsingI.WickFour

variable {N : ℕ+} {μ : FieldLaw N} {S : MomentFamily N} {W : JointDistribution 2 (Fin N)}

/-- The moment of any word against an ordered product is the integral of
its Wick kernel. The tube condition is only needed where the product is nonzero. -/
theorem moment_integral_of_ordered (hm : RepresentsMoments μ S)
    {n : ℕ} {l : Fin n → Fin N} {K : ComplexConfig 2 n → ℂ}
    (he : ∀ t : ZeroTest 2 n, Integrable (fun x => K (wickRotate x) * t.val x) ∧
      S n l t.val = ∫ x, K (wickRotate x) * t.val x)
    (f : Fin n → RealTest)
    (hc : ∀ i, HasCompactSupport (f i : Point 2 → ℝ))
    (hp : ∀ i x, x ∈ tsupport (f i : Point 2 → ℝ) → 0 < x 0)
    (ho : ∀ i j, i < j → ∀ x y, x ∈ tsupport (f i : Point 2 → ℝ) →
      y ∈ tsupport (f j : Point 2 → ℝ) → x 0 < y 0) :
    Integrable (fun x => K (wickRotate x) * ∏ i, (f i (x i) : ℂ)) ∧
    (mixedMoment μ (fun i => componentTest (l i) (f i)) : ℂ) =
      (∫ x, K (wickRotate x) * ∏ i, (f i (x i) : ℂ)) ∧
    ∀ x : Config 2 n, (∏ i, (f i (x i) : ℂ)) ≠ 0 → wickRotate x ∈ forwardTube 2 n := by
  obtain ⟨_, t, ht, hmt⟩ := hm n l f
  obtain ⟨hv, _, htube⟩ := IsingI.ordered_tensor f hc hp ho t ht
  have ht' (x : Config 2 n) : t x = ∏ i, (f i (x i) : ℂ) := by
    rw [ht, Complex.ofReal_prod]
  simp_rw [← ht']
  obtain ⟨hint, heq⟩ := he ⟨t, hv⟩
  exact ⟨hint, hmt.symm.trans heq, fun x hx => htube x (subset_tsupport _ hx)⟩

/-- One separated four-point test of a single component suffices. A Wick
factorization on the boundary would force the same factorization under
the integral on this Euclidean product. -/
theorem truncated_of_ordered (hm : RepresentsMoments μ S) (hw : IsJointWickPair S W)
    (c : Fin N) (f : Fin 4 → RealTest)
    (hc : ∀ i, HasCompactSupport (f i : Point 2 → ℝ))
    (hp : ∀ i x, x ∈ tsupport (f i : Point 2 → ℝ) → 0 < x 0)
    (ho : ∀ i j, i < j → ∀ x y, x ∈ tsupport (f i : Point 2 → ℝ) →
      y ∈ tsupport (f j : Point 2 → ℝ) → x 0 < y 0)
    (h₄ : centeredFourthCumulant μ.toMeasure (fun i ω => ω (componentTest c (f i))) ≠ 0) :
    HasNonzeroTruncatedFourPoint (fun n => W n (fun _ => c)) := by
  obtain ⟨F, hF, _, hbF, heF⟩ := hw 4 (fun _ => c)
  obtain ⟨G, hG, _, hbG, heG⟩ := hw 2 (fun _ => c)
  by_contra h
  have hz := IsingI.eq_zero_of_boundary_prod_zero (differentiableOn_truncated hF hG)
    (tendsto_zero_of_factorization hF hG hbF hbG h)
  obtain ⟨_, hmoment, htube⟩ := moment_integral_of_ordered hm heF f hc hp ho
  have h₂ (i j : Fin 4) (hij : i < j) :
      Integrable (fun y => G (wickRotate y) * ((f i (y 0) : ℂ) * (f j (y 1) : ℂ))) ∧
      ((∫ ω, ω (componentTest c (f i)) * ω (componentTest c (f j)) ∂μ.toMeasure : ℝ) : ℂ) =
        ∫ y, G (wickRotate y) * ((f i (y 0) : ℂ) * (f j (y 1) : ℂ)) := by
    have hpair (a b : Fin 2) (hab : a < b) : ![i, j] a < ![i, j] b := by
      fin_cases a <;> fin_cases b <;> first | exact hij | exact absurd hab (by decide)
    have hm' := moment_integral_of_ordered hm heG (pair f i j) (fun a => hc _)
      (fun a => hp _) (fun a b hab => ho _ _ (hpair a b hab))
    simpa only [mixedMoment, Fin.prod_univ_two, pair, Matrix.cons_val_zero,
      Matrix.cons_val_one] using And.intro hm'.1 hm'.2.1
  have hwick := integral_wick_mul (fun _ _ y => G (wickRotate y))
    (fun i y => (f i y : ℂ)) (fun i j hij => (h₂ i j hij).1)
  have hsplit (x : Config 2 4) :
      F (wickRotate x) * ∏ i, (f i (x i) : ℂ) =
        wickSum (fun i j => G (wickRotate (pair x i j))) * ∏ i, (f i (x i) : ℂ) := by
    by_cases hx : (∏ i, (f i (x i) : ℂ)) = 0
    · rw [hx, mul_zero, mul_zero]
    exact congrArg (· * ∏ i, (f i (x i) : ℂ)) (sub_eq_zero.mp (hz _ (htube x hx)))
  apply h₄
  apply sub_eq_zero.mpr
  apply Complex.ofReal_injective
  simp_rw [hsplit] at hmoment
  rw [hwick.2] at hmoment
  simpa only [mixedMoment, wickSum, Complex.ofReal_add, Complex.ofReal_mul,
    (h₂ 0 1 (by decide)).2, (h₂ 2 3 (by decide)).2, (h₂ 0 2 (by decide)).2,
    (h₂ 1 3 (by decide)).2, (h₂ 0 3 (by decide)).2, (h₂ 1 2 (by decide)).2] using hmoment

/-- Choose four nonnegative bumps in successive positive time intervals.
No change of the field law or of the reconstruction is involved. -/
theorem truncated_of_negative (hm : RepresentsMoments μ S) (hw : IsJointWickPair S W)
    (c : Fin N)
    (h₄ : ∀ f : Fin 4 → RealTest, (∀ i, f i ≠ 0 ∧ ∀ x, 0 ≤ f i x) →
      centeredFourthCumulant μ.toMeasure (fun i ω => ω (componentTest c (f i))) < 0) :
    HasNonzeroTruncatedFourPoint (fun n => W n (fun _ => c)) := by
  obtain ⟨f, hf, hc, hp, ho⟩ := IsingI.exists_ordered_tests
  exact truncated_of_ordered hm hw c f hc hp ho (h₄ f hf).ne

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Wick
end
