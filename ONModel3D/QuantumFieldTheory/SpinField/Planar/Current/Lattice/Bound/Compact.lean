module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Bound.Slot
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Compact.Limit

/-!
# Subsequences for all mixed words

The basic labels form a finite set, so the finite words are countable.
One diagonal subsequence of any vanishing sequence of spacings serves
all words, all orders of differences and all moving centers.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Bound

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Gap (Compact.OnDense Compact.dense_subsequence Compact.pointLimit
  Compact.reindex_charts)
open Stress.Fixed.Gap.Screen.Flow (BoundedPrediction)
open scoped Topology ContDiff

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ : ℝ} {a : ℕ → Spacing}

/-- One real kernel for each word of spin components and bond directions. -/
abbrev BaseKernel : Type := ∀ m : ℕ, (Fin m → Base) → Config 2 m → ℝ

/-- The limit is analytic at distinct points and contains the limits of
all differences along moving centers. -/
structure BaseLimit (ν : ProbabilityMeasure (SpinConfiguration 2)) (z : Spacing → Spacing)
    (a : ℕ → Spacing) (H : BaseKernel) : Prop where
  analytic : ∀ {m : ℕ} (b : Fin m → Base) {y : Config 2 m}, Function.Injective y →
    AnalyticAt ℝ (H m b) y
  converges : ∀ {β : ℕ → ℕ}, Tendsto β atTop atTop → ∀ {m : ℕ} (b : Fin m → Base)
    (I : List (Fin m × Fin 3)), Difference.Converges (a ∘ β)
      (fun k => baseWord ν z (a (β k)) b) I 1 (derivatives I (H m b))

theorem exists_baseLimit (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : BoundedTwist)
    (hp : BoundedPrediction) (ha : Vanishing a) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ H : BaseKernel, BaseLimit ν z (a ∘ φ) H := by
  let I := Σ m : ℕ, Fin m → Base
  let F := fun (i : I) (k : ℕ) => baseWord ν z (a k) i.2
  have hf : ∀ i : I, Difference.HasCharts a (F i) := fun i => hasCharts hν hS h ht hp ha i.2
  obtain ⟨φ, hφ, hd⟩ := Compact.dense_subsequence (d := fun i : I => i.1) (F := F) hf ha
  have hA : Vanishing (a ∘ φ) := ha.comp hφ.tendsto_atTop
  let U {m : ℕ} (b : Fin m → Base) (k : ℕ) := baseWord ν z (a (φ k)) b
  have hc {m : ℕ} (b : Fin m → Base) : Compact.OnDense (a ∘ φ) (U b) := hd ⟨m, b⟩
  have hh {m : ℕ} (b : Fin m → Base) : Difference.HasCharts (a ∘ φ) (U b) :=
    Compact.reindex_charts (hf ⟨m, b⟩) hφ.tendsto_atTop
  exact ⟨φ, hφ, fun _ b => Compact.pointLimit (a ∘ φ) (U b),
    fun b _ hy => (hc b).analytic (hh b) hA hy,
    fun hβ _ b J => (hc b).differences (hh b) hA hβ J⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Bound
end
