module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Limit.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Exterior.Rows
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Compact

/-!
# All fixed magnetic and tensor words

The pointwise limit is defined by independent half-separations.
A single radial estimate gives the same limit for all relative rates.
The compact lattice charts transfer it to all position derivatives.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Scaling NonGaussian MeasureTheory Filter QFTInfra.Field.CorrelationFunction
open Expansion.Compact (packed Shrinks Pointwise)
open scoped Topology ContDiff

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ B r : ℝ} {k m n : ℕ}

theorem packed_tendsto (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (B : ℝ) (A : Fin k → Tensor) (l : Fin m → Fin 2)
    {v : Config 2 (k+m)} (hv : Function.Injective v) :
    Tendsto (fun w => packed K Δ B A w l v) (positive k) (𝓝 (limit K Δ B A l v)) := by
  have hd : ∀ u ∈ ({v} : Set (Config 2 (k+m))), Function.Injective u := by simpa using hv
  obtain ⟨a,C,hr⟩ := Exterior.rows hν hS h B A l isCompact_singleton hd
  obtain ⟨g,hg⟩ := hr.uniform hν hS h ht
  let u : ({v} : Set (Config 2 (k+m))) := ⟨v,rfl⟩
  have hp : Tendsto (fun w => packed K Δ B A w l v) (positive k) (𝓝 (g u)) :=
    hg.tendsto_at u
  rw [limit,hp.limUnder_eq]
  exact hp

theorem pointwise (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (B : ℝ) (A : Fin k → Tensor) (l : Fin m → Fin 2) :
    Pointwise K Δ B A l (limit K Δ B A l) :=
  fun _ hw _ hv => (packed_tendsto hν hS h ht B A l hv).comp (tendsto_positive hw)

theorem analytic (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (B : ℝ) (A : Fin k → Tensor) (l : Fin m → Fin 2)
    {v : Config 2 (k+m)} (hv : Function.Injective v) :
    AnalyticAt ℝ (limit K Δ B A l) v :=
  (pointwise hν hS h ht B A l).analytic hν hS h ht hv

theorem derivatives (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (B : ℝ) (A : Fin k → Tensor) (l : Fin m → Fin 2)
    (I : List (Fin (k+m) × Fin 3)) {L : Set (Config 2 (k+m))}
    (hL : IsCompact L) (hi : ∀ y ∈ L, Function.Injective y) :
    TendstoUniformlyOn (fun w => Fixed.derivatives I (packed K Δ B A w l))
      (Fixed.derivatives I (limit K Δ B A l)) (positive k) L :=
  (pointwise hν hS h ht B A l).uniform hν hS h ht I hL hi

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple
end
