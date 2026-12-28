module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Contact.Section

/-! The canonical single-stress functional on overlapping tests. Its
existence and its value require no mixed point kernel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace Insertion

open QFTInfra.CFT
open Critical.Interaction hiding radius
open Scaling NonGaussian QFTInfra.Field.CorrelationFunction

variable {n : ℕ} {x : Point 2} {y : Config 2 (n+1)} {u v : ℝ}
  {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {Z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
  {W : JointDistribution 2 (Fin 2)} {K₀ : Kernel 2}
variable {G : ScalarStressKernel 2 (Fin 2)} {Δ : ℝ}
variable {f : Fin n → SpinTest 2} {A : Point 2 → Tensor}

theorem magnetic_hasLimit (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S Z μ M W K₀ Δ)
    (B : ℝ) : HasInsertionLimit (magneticExtension K₀) Δ B := by
  intro m g hg D hD
  constructor
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact splitDensity_integrable h.moments h.primary (magnetic_compat K₀) hg hD ht
  apply cauchy_map_iff_exists_tendsto.mp
  refine Metric.cauchy_iff.mpr ⟨inferInstance, ?_⟩
  intro ε hε
  obtain ⟨j,hj⟩ := (magnetic_approx hν hS h B hg hD (ε/2) (half_pos hε)).exists
  let c := ∫ p, sectionDensity K₀ Δ B g D j p
  refine ⟨Metric.ball c (ε/2), hj, ?_⟩
  intro x hx y hy
  have hy' : dist c y < ε/2 := by rw [dist_comm]; exact hy
  exact (dist_triangle x c y).trans_lt
    ((add_lt_add (Metric.mem_ball.mp hx) hy').trans_eq (add_halves ε))

theorem magnetic_limit (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S Z μ M W K₀ Δ)
    (B : ℝ) (hf : ∀ i, HasCompactSupport ⇑(f i)) (hA : IsWindow A) :
    Tendsto (fun t => ∫ p, magneticSplitDensity K₀ Δ B f A t p) (𝓝[>] 0)
      (𝓝 (magneticInsertion K₀ Δ B n f A)) := by
  have hl := ((magnetic_hasLimit hν hS h B).limit hf hA).2
  rw [splitInsertion_eq_magnetic (magnetic_compat K₀)] at hl
  refine hl.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact integral_congr_ae (splitDensity_ae_magnetic (magnetic_compat K₀) f A ht)

theorem limit_of_scaling (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S Z μ M W K₀ Δ)
    (B : ℝ) (hG : ∀ m (l : Fin m → Fin 2) (z : Config 2 m), Function.Injective z →
      G m (.inl ∘ l) z = K₀ m l z) : HasInsertionLimit G Δ B := by
  intro m g hg D hD
  constructor
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact splitDensity_integrable h.moments h.primary hG hg hD ht
  refine ⟨_, (magnetic_limit hν hS h B hg hD).congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact integral_congr_ae (splitDensity_ae_magnetic hG g D ht).symm

theorem section_tendsto (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S Z μ M W K₀ Δ)
    (B : ℝ) (hf : ∀ i, HasCompactSupport ⇑(f i)) (hA : IsWindow A) :
    Tendsto (fun j => ∫ p, sectionDensity K₀ Δ B f A j p) atTop
      (𝓝 (magneticInsertion K₀ Δ B n f A)) := by
  have hl := ((magnetic_hasLimit hν hS h B).limit hf hA).2
  rw [splitInsertion_eq_magnetic (magnetic_compat K₀)] at hl
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [magnetic_approx hν hS h B hf hA (ε/2) (half_pos hε)] with j hj
  rw [dist_comm]
  exact (le_of_tendsto (hl.dist tendsto_const_nhds) (hj.mono fun _ h => h.le)).trans_lt (half_lt_self hε)

end Insertion

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
