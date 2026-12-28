module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Definition.LatticeCorrelation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Bound.Point
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Period

/-!
# Polarized lattice correlations in the five basic insertions

Every label is a linear combination of the spin components and the bond
directions. The correlation of any word is the corresponding finite sum.
In particular it inherits the nearest-distance bound of the basic words.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Bound

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Gap.Screen.Flow (atom_shift BoundedPrediction)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ γ : ℝ} {n : ℕ}

/-- The prediction of one bond follows from the standard cylinder bound. -/
theorem boundedPrediction (hν : IsFreeBoundaryState betaChi ν) (ht : BoundedTwist) :
    BoundedPrediction :=
  (Stress.Fixed.Gap.Screen.Period.boundedMirror hν ht).predictions hν ht

/-- The coefficients of a polarized label. -/
def weight : Label → Base → ℝ
  | .inl v, .inl i => v i
  | .inr (_, u), .inr i => u i
  | _, _ => 0

/-- The power of the nearest distance carried by a label. -/
def decay (γ : ℝ) : Label → ℝ
  | .inl _ => γ
  | .inr _ => 2

theorem weight_power (γ : ℝ) (l : Label) (b : Base) (h : weight l b ≠ 0) :
    power γ b = decay γ l := by
  cases l <;> cases b <;> first | rfl | exact (h rfl).elim

theorem observable_expansion (z : Spacing → Spacing) (a : Spacing) (l : Label) (p : Site)
    (σ : SpinConfiguration 2) : observable z a l p σ = ∑ b : Base, weight l b *
      base z a b (QFTInfra.Lattice.MaximalCorrelation.translate p σ) := by
  rw [Fintype.sum_sum_type]
  cases l with
  | inl v =>
    simp only [observable, spinValue, weight, base, zero_mul, Finset.sum_const_zero, add_zero,
      Finset.mul_sum, QFTInfra.Lattice.MaximalCorrelation.translate]
    exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _
  | inr u =>
    simp only [observable, weight, base, zero_mul, Finset.sum_const_zero, zero_add,
      Finset.mul_sum, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← congrFun (atom_shift i p) σ, mul_left_comm]
    rfl

/-- Expand all polarizations at the same time. -/
theorem latticeCorrelation_expansion (ν : ProbabilityMeasure (SpinConfiguration 2))
    (z : Spacing → Spacing) (a : Spacing) (l : Fin n → Label) (p : Fin n → Site) :
    latticeCorrelation ν (observable z) a l p =
      ∑ b : Fin n → Base, (∏ i, weight (l i) (b i)) * baseWord ν z a b p := by
  have hi (b : Fin n → Base) : Integrable (fun σ => ∏ i, base z a (b i)
      (QFTInfra.Lattice.MaximalCorrelation.translate (p i) σ)) ν.toMeasure :=
    (IsBoundedObservable.prod (fun i σ => base z a (b i)
      (QFTInfra.Lattice.MaximalCorrelation.translate (p i) σ))
      (fun i => (base_bounded z a (b i)).translate _)).integrable _
  have he (σ : SpinConfiguration 2) : ∏ i, observable z a (l i) (p i) σ =
      ∑ b : Fin n → Base, (∏ i, weight (l i) (b i)) * ∏ i, base z a (b i)
        (QFTInfra.Lattice.MaximalCorrelation.translate (p i) σ) := by
    simp only [observable_expansion, Fintype.prod_sum, Finset.prod_mul_distrib]
  simp only [latticeCorrelation, he]
  rw [integral_finsetSum _ fun b _ => (hi b).const_mul _]
  exact Finset.sum_congr rfl fun b _ => integral_const_mul _ _

/-- All mixed products of currents and spins are controlled at arbitrary
positions. The distances may be decreased, and each is cut off at one. -/
theorem nearest_bound (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : BoundedTwist)
    (hγ : Δ < γ) (hγ' : γ < 3 / 2) (l : Fin n → Label) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ a : Spacing in atBot, ∀ (p : Fin n → Site) (r : Fin n → ℝ),
      (∀ i, 0 ≤ r i) → (∀ i, r i ≤ 1) →
      (∀ i j, i ≠ j → r i ≤ a.val * dist (p i) (p j)) →
      |latticeCorrelation ν (observable z) a l p| ≤
        C * ∏ i, (a.val + r i) ^ (-decay γ (l i)) := by
  obtain ⟨C, hC, hc⟩ := baseWord_bound hν hS h ht (boundedPrediction hν ht) hγ hγ' n
  let A := ∑ b : Fin n → Base, |∏ i, weight (l i) (b i)|
  have hA : 0 ≤ A := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨(A + 1) * C, by positivity, ?_⟩
  filter_upwards [hc] with a ha p r hr hr' hd
  have hP : 0 ≤ ∏ i, (a.val + r i) ^ (-decay γ (l i)) := Finset.prod_nonneg fun i _ =>
    Real.rpow_nonneg (add_nonneg (show 0 < a.val from a.property).le (hr i)) _
  rw [latticeCorrelation_expansion]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ b : Fin n → Base, |∏ i, weight (l i) (b i)| *
        (C * ∏ i, (a.val + r i) ^ (-decay γ (l i))) := by
      refine Finset.sum_le_sum fun b _ => ?_
      rw [abs_mul]
      by_cases hw : ∏ i, weight (l i) (b i) = 0
      · simp [hw]
      refine mul_le_mul_of_nonneg_left ((ha b p r hr hr' hd).trans_eq ?_) (abs_nonneg _)
      congr 1
      exact Finset.prod_congr rfl fun i _ => by
        rw [weight_power γ (l i) (b i) (Finset.prod_ne_zero_iff.mp hw i (Finset.mem_univ i))]
    _ = A * (C * ∏ i, (a.val + r i) ^ (-decay γ (l i))) := (Finset.sum_mul _ _ _).symm
    _ ≤ (A + 1) * (C * ∏ i, (a.val + r i) ^ (-decay γ (l i))) :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (mul_nonneg hC.le hP)
    _ = _ := (mul_assoc _ _ _).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Bound
end
