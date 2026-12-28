module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Kernel.Positive
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Conservation.Reflection

/-!
# The kernel agrees with the independent-width limit

A common choice of half-separation computes the full limit. This
identifies the value for every label ordering and gives analyticity
at all separated configurations.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Scaling NonGaussian MeasureTheory Filter QFTInfra.Field.CorrelationFunction
open Fixed Fixed.Construction
open Fixed.Shell.Visitor (physical width)
open scoped Topology ContDiff

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ B r : ℝ} {k m n : ℕ}

open Expansion.Compact (packed)

theorem arranged_limit (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (B : ℝ) (A : Fin k → Tensor) (l : Fin m → Fin 2)
    {v : Config 2 (k+m)} (hv : Function.Injective v) :
    Tendsto (fun r => read ν z Δ B r (k+m) (arrange A l) v) (𝓝[>] 0)
      (𝓝 (limit K Δ B (Splitting.symmetricPart ∘ A) l v)) := by
  have h₁ := packed_tendsto hν hS h ht B (Splitting.symmetricPart ∘ A) l hv
  exact (h₁.comp (tendsto_equal k)).congr' ((read_arrange hν hS h B A l hv).mono fun _ he => he.symm)

theorem kernel_arrange (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (B : ℝ) (A : Fin k → Tensor) (l : Fin m → Fin 2)
    {v : Config 2 (k+m)} (hv : Function.Injective v) :
    kernel ν z Δ B (k+m) (arrange A l) v =
      limit K Δ B (Splitting.symmetricPart ∘ A) l v :=
  (arranged_limit hν hS h ht B A l hv).limUnder_eq

theorem width_limit (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (B : ℝ) (n : ℕ) (s : Fin n → Fin 2 ⊕ Tensor) (v : Config 2 n)
    (hv : Function.Injective v) : WidthLimit ν z Δ B s v := by
  obtain ⟨k,m,e,A,l,he⟩ := order s
  apply WidthLimit.of_reindex e
  rw [he,WidthLimit,kernel_arrange hν hS h ht B A l (hv.comp e.injective)]
  exact arranged_limit hν hS h ht B A l (hv.comp e.injective)

theorem kernel_permutes (ν : ProbabilityMeasure (SpinConfiguration 2))
    (z : Spacing → Spacing) (Δ B : ℝ) : Conservation.Permutes (kernel ν z Δ B) :=
  fun _ l v _ e => kernel_reindex ν z Δ B l v e

theorem kernel_analytic (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (B : ℝ) (n : ℕ) (s : Fin n → Fin 2 ⊕ Tensor) {v : Config 2 n}
    (hv : Function.Injective v) : AnalyticAt ℝ (kernel ν z Δ B n s) v := by
  obtain ⟨k,m,e,A,l,he⟩ := order s
  have hp : AnalyticAt ℝ (fun u : Config 2 n => u ∘ e) v :=
    (analyticAt_pi_iff (f := fun i (u : Config 2 n) => u (e i))).mpr
      fun i => (ContinuousLinearMap.proj (e i) : Config 2 n →L[ℝ] Point 2).analyticAt v
  have ha := analytic hν hS h ht B (Splitting.symmetricPart ∘ A) l (hv.comp e.injective)
  refine (ha.comp (f := fun u : Config 2 n => u ∘ e) hp).congr ?_
  filter_upwards [(isOpen_injective_config _).mem_nhds hv] with u hu
  change limit K Δ B (Splitting.symmetricPart ∘ A) l (u ∘ e) = _
  rw [← kernel_reindex ν z Δ B s u e, he,
    kernel_arrange hν hS h ht B A l ((show Function.Injective u from hu).comp e.injective)]

theorem kernel_smooth (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist) (B : ℝ) :
    Conservation.Smooth (kernel ν z Δ B) :=
  fun n s _ hv => (kernel_analytic hν hS h ht B n s hv).contDiffAt.contDiffWithinAt

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple
end
