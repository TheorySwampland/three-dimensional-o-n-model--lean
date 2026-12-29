module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint.Limit.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint.Compact.Collection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint.Compact.Label
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Word.Expansion

/-!
# Compactness of the joint lattice words

Every vanishing sequence of spacings has a subsequence along which all
words of spins, bond currents and the fixed local tensor converge at
distinct points, with all their differences.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint.Compact

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Stress.Fixed Stress.Fixed.Construction
open scoped Topology ContDiff

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ : ℝ} {a : ℕ → Spacing}
    {U : LocalTensor} {n : ℕ}

/-- Extend a kernel of the basic words by linearity in every label. -/
def polarize (H : Collection Basis) : Mixed :=
  fun n l x => ∑ b : Fin n → Basis, (∏ i, coefficient (l i) (b i)) * H n b x

theorem WordLimit.isLimit {H : Collection Basis}
    (hH : WordLimit ν a (fun b k => basic z U (a k) b) H) (hν : IsFreeBoundaryState betaChi ν)
    (hU : IsLocalTensor ν U) (hV : ∀ b, Tame a (fun k => basic z U (a k) b))
    (ha : Vanishing a) : Limit.IsLimit ν z U a (polarize H) := by
  have han n (l : Fin n → Label) (y : Config 2 n) (hy : Function.Injective y) :
      AnalyticAt ℝ (polarize H n l) y := by
    have hs := Finset.analyticAt_fun_sum (𝕜 := ℝ) Finset.univ
      (f := fun (b : Fin n → Basis) x => (∏ i, coefficient (l i) (b i)) * H n b x) (c := y)
      fun b _ => analyticAt_const.mul (hH.analytic b hy)
    exact hs
  refine ⟨han, fun β hβ n l D => ?_⟩
  have hA : Vanishing (a ∘ β) := ha.comp hβ
  have he (k : ℕ) : latticeCorrelation ν (Joint.observable z U) (a (β k)) l = fun p =>
      ∑ b : Fin n → Basis, (∏ i, coefficient (l i) (b i)) *
        Transfer.productWord ν (fun i => basic z U (a (β k)) (b i)) p :=
    funext (latticeCorrelation_basic hU z (a (β k)) l)
  have h₀ : Difference.Converges (a ∘ β)
      (fun k => latticeCorrelation ν (Joint.observable z U) (a (β k)) l) [] 1
      (polarize H n l) := by
    intro x y hy hx
    simp only [he]
    rw [one_mul]
    refine tendsto_finsetSum _ fun b _ => ?_
    have ht := hH.converges hβ b [] x y hy hx
    rw [one_mul] at ht
    exact ht.const_mul _
  refine h₀.all hA (fun y hy => (han n l y hy).contDiffAt.contDiffWithinAt) (fun p I => ?_) D
  intro L hL hi
  choose C hC hb using fun b : Fin n → Basis =>
    ((charts hν ha fun i => hV (b i)).locallyBounded ha (p :: p :: I)) L hL hi
  refine ⟨∑ b : Fin n → Basis, |∏ i, coefficient (l i) (b i)| * C b,
    Finset.sum_nonneg fun b _ => mul_nonneg (abs_nonneg _) (hC b), ?_⟩
  filter_upwards [hβ.eventually (eventually_all.mpr hb)] with k hk x hx
  rw [he, differences_expansion]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hk b x hx) (abs_nonneg _)

/-- Compactness for all numbers of spins, currents and stress tensors. -/
theorem exists_limit (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (hU : IsLocalTensor ν U)
    (hT : TensorBound U) (ha : Vanishing a) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ G : Mixed, Limit.IsLimit ν z U (a ∘ φ) G := by
  obtain ⟨φ, hφ, H, hH⟩ := exists_wordLimit hν ha (tame_basic hν hS h hU hT ha)
  have hA : Vanishing (a ∘ φ) := ha.comp hφ.tendsto_atTop
  have hb := tame_basic hν hS h hU hT hA
  exact ⟨φ, hφ, polarize H, WordLimit.isLimit hH hν hU hb hA⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint.Compact
end
