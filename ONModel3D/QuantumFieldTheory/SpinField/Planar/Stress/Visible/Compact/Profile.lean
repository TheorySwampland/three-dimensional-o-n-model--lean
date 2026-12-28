module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Compact.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Compact.Limit

/-!
# A single analytic profile for all magnetic spectators

Take the diagonal subsequence once, at the level of the undifferentiated
readings. A profile retains the motion of its first argument, so that
differences can also fall on the local insertion.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction Construction.ContactGrid
open Construction.Response (mesh mesh_val mesh_vanishing)
open scoped Topology ContDiff

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ p : ℝ}
    {c : Part} {n : ℕ → ℕ} {Z : Local c n} {m : ℕ}

namespace PointSource

variable {V : PointSource n}

/-- The first location is the source, the other locations are spectators. -/
abbrev Family := ∀ m : ℕ, (Fin m → Fin 2) → Config 2 (m + 1) → ℝ

/-- Reindex all the source data by a common mesh map. -/
def along (V : PointSource n) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    PointSource (n ∘ φ) where
  X := V.X ∘ φ
  r := V.r ∘ φ
  bounded j := V.bounded (φ j)
  support j := V.support (φ j)
  shrinks K := hφ.eventually (V.shrinks K)

/-- An analytic limit together with convergence at moving lattice locations. -/
structure Profile (V : PointSource n) (ν : ProbabilityMeasure (SpinConfiguration 2))
    (z : Spacing → Spacing) (H : Family) : Prop where
  analytic : ∀ {m : ℕ} (l : Fin m → Fin 2) {y : Config 2 (m + 1)}, Function.Injective y →
    AnalyticAt ℝ (H m l) y
  converges : ∀ {β : ℕ → ℕ}, Tendsto β atTop atTop → ∀ {m : ℕ} (l : Fin m → Fin 2)
    (I : List (Fin (m + 1) × Fin 3)), Difference.Converges (mesh ∘ n ∘ β)
      (V.mixedWord ν z l ∘ β) I 1 (derivatives I (H m l))

theorem Degree.exists_profile (hd : V.Degree p) (hn : Tendsto n atTop atTop)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist) :
    ∃ (φ : ℕ → ℕ) (hφ : StrictMono φ) (H : Family),
      (V.along hφ.tendsto_atTop).Profile ν z H := by
  let ι := Σ m : ℕ, Fin m → Fin 2
  let F := fun i : ι => V.mixedWord ν z i.2
  have ha : Vanishing (mesh ∘ n) := mesh_vanishing.comp hn
  have hf : ∀ i : ι, Difference.HasCharts (mesh ∘ n) (F i) :=
    fun i => hd.hasCharts hn hν hS h ht i.2
  obtain ⟨φ, hφ, hφd⟩ := Compact.dense_subsequence (d := fun i : ι => i.1 + 1) (F := F) hf ha
  let a := mesh ∘ n ∘ φ
  let W := V.along hφ.tendsto_atTop
  have hA : Vanishing a := ha.comp hφ.tendsto_atTop
  have hc {m : ℕ} (l : Fin m → Fin 2) : Compact.OnDense a (W.mixedWord ν z l) := hφd ⟨m, l⟩
  have hh {m : ℕ} (l : Fin m → Fin 2) : Difference.HasCharts a (W.mixedWord ν z l) :=
    Compact.reindex_charts (hf ⟨m, l⟩) hφ.tendsto_atTop
  refine ⟨φ, hφ, fun _ l => Compact.pointLimit a (W.mixedWord ν z l), ?_, ?_⟩
  · exact fun {_} l {_} hy => (hc l).analytic (hh l) hA hy
  exact fun {_} hβ {_} l I => (hc l).differences (hh l) hA hβ I

end PointSource

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap
end
