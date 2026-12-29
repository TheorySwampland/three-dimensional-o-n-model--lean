module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint.Compact.Chart
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Compact.Limit

/-!
# Common subsequences for a countable collection of insertions

One subsequence of any vanishing sequence of spacings serves all finite
words in the collection, all orders of differences and all moving
centers. The limits are analytic at distinct points.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint.Compact

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Gap (Compact.OnDense Compact.dense_subsequence Compact.pointLimit
  Compact.reindex_charts)
open scoped Topology ContDiff

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {a : ℕ → Spacing} {ι : Type}
    {V : ι → ℕ → Observable}

/-- One real kernel for each finite word from the collection. -/
abbrev Collection (ι : Type) : Type := ∀ m : ℕ, (Fin m → ι) → Config 2 m → ℝ

/-- The limits of all words, with their differences and moving centers. -/
structure WordLimit (ν : ProbabilityMeasure (SpinConfiguration 2)) (a : ℕ → Spacing)
    (V : ι → ℕ → Observable) (H : Collection ι) : Prop where
  analytic : ∀ {m : ℕ} (l : Fin m → ι) {y : Config 2 m}, Function.Injective y →
    AnalyticAt ℝ (H m l) y
  converges : ∀ {β : ℕ → ℕ}, Tendsto β atTop atTop → ∀ {m : ℕ} (l : Fin m → ι)
    (I : List (Fin m × Fin 3)), Difference.Converges (a ∘ β)
      (fun k => Transfer.productWord ν (fun i => V (l i) (β k))) I 1 (derivatives I (H m l))

theorem exists_wordLimit [Countable ι] (hν : IsFreeBoundaryState betaChi ν) (ha : Vanishing a)
    (hV : ∀ i, Tame a (V i)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ H : Collection ι,
      WordLimit ν (a ∘ φ) (fun i k => V i (φ k)) H := by
  let I := Σ m : ℕ, Fin m → ι
  let F := fun (i : I) (k : ℕ) => Transfer.productWord ν (fun j => V (i.2 j) k)
  have hf : ∀ i : I, Difference.HasCharts a (F i) := fun i => charts hν ha fun j => hV (i.2 j)
  obtain ⟨φ, hφ, hd⟩ := Compact.dense_subsequence (d := fun i : I => i.1) (F := F) hf ha
  have hA : Vanishing (a ∘ φ) := ha.comp hφ.tendsto_atTop
  let U {m : ℕ} (l : Fin m → ι) (k : ℕ) := Transfer.productWord ν (fun j => V (l j) (φ k))
  have hc {m : ℕ} (l : Fin m → ι) : Compact.OnDense (a ∘ φ) (U l) := hd ⟨m, l⟩
  have hh {m : ℕ} (l : Fin m → ι) : Difference.HasCharts (a ∘ φ) (U l) :=
    Compact.reindex_charts (hf ⟨m, l⟩) hφ.tendsto_atTop
  exact ⟨φ, hφ, fun _ l => Compact.pointLimit (a ∘ φ) (U l),
    fun l _ hy => (hc l).analytic (hh l) hA hy,
    fun hβ _ l J => (hc l).differences (hh l) hA hβ J⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint.Compact
end
