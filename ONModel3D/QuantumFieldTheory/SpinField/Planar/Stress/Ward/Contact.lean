module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Contact.Limit

/-! The single insertion is canonical for every overlapping test word.
Its Ward normalization is determined by the magnetic four-point reading. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation Filter MeasureTheory
open scoped Topology

open Critical.Interaction Scaling NonGaussian QFTInfra.CFT QFTInfra.Field.CorrelationFunction

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {Z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
  {W : JointDistribution 2 (Fin 2)} {K₀ : Kernel 2} {Δ B : ℝ}
  {G : ScalarStressKernel 2 (Fin 2)}

/-- The magnetic contact functional realizes any compatible separated kernel. -/
theorem insertion_of_point_splitting (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S Z μ M W K₀ Δ)
    (hG : ∀ m (l : Fin m → Fin 2) (z : Config 2 m), Function.Injective z →
      G m (.inl ∘ l) z = K₀ m l z)
    (hg : G.IsConformal (fun _ => Δ)) (hp : HasPointSplitting G Δ B) :
    IsStressInsertion G Δ B (magneticInsertion K₀ Δ B) :=
  (Insertion.centerTail_of_scaling hν hS h B hG).insertion hν hS h hG hg hp

/-- The full Ward identity requires no independent contact estimate. -/
theorem ward_of_point_splitting (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S Z μ M W K₀ Δ)
    (hG : ∀ m (l : Fin m → Fin 2) (z : Config 2 m), Function.Injective z →
      G m (.inl ∘ l) z = K₀ m l z)
    (hg : G.IsConformal (fun _ => Δ)) (hp : HasPointSplitting G Δ B)
    (ht : HasStressThreePoint G Δ) :
    Ward μ Δ (magneticInsertion K₀ Δ B) :=
  ward_of_center_tail hν hS h hG hg hp ht (Insertion.centerTail_of_scaling hν hS h B hG)

/-- A nonzero four-spin measurement supplies the Ward normalization. -/
theorem ward_of_shear_limit (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S Z μ M W K₀ Δ)
    (hG : ∀ m (l : Fin m → Fin 2) (z : Config 2 m), Function.Injective z →
      G m (.inl ∘ l) z = K₀ m l z)
    (hg : G.IsConformal (fun _ => Δ)) (hp : HasPointSplitting G Δ B)
    (hB : B ≠ 0) (hl : Tendsto (shearSquare (K₀ 4) Δ) (𝓝[>] 0) (𝓝 B)) :
    Ward μ Δ (magneticInsertion K₀ Δ B) :=
  ward_of_measured_shear hν hS h hG hg hp hB hl (Insertion.centerTail_of_scaling hν hS h B hG)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
