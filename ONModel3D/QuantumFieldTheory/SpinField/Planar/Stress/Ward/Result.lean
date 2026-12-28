module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Unitarity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Small
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion

/-! The Ward identity with the parameters of the given XY scaling limit.
Three-spin fusion determines the affine moments. Positivity removes the
residual primary vector. Only the signed center tail is needed at contact. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation Filter MeasureTheory
open scoped Topology

open Critical.Interaction Scaling NonGaussian QFTInfra.CFT QFTInfra.Field.CorrelationFunction

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ B : ℝ}
    {G : ScalarStressKernel 2 (Fin 2)} {T : Insertion}

/-- Both translation and the first spatial moments follow from the separated
kernel, splitting and the three-point normalization. -/
theorem affine_of_splitting (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (hG : ∀ m (l : Fin m → Fin 2) (z : Config 2 m), Function.Injective z →
      G m (.inl ∘ l) z = K m l z)
    (hg : G.IsConformal (fun _ => Δ)) (hp : HasPointSplitting G Δ B)
    (ht : HasStressThreePoint G Δ) : WardFlux.AffineLimit G K Δ := by
  have hk : WardFlux.MagneticSmooth K := fun n l x hx => (h.analytic n l x hx).contDiffAt
  have hl := WardFlux.leading_of_fusion hν hS h hG hg hp ht
    (Fusion.magnetic_of_conformal hν hS h)
  have hc := WardFlux.unitControl_of_limit hν hS h hG hg hp
  have hb := Insertion.Radial.boundedOrbit hν hS h hG hg
  have hq := WardFlux.translation_of_leading hl hg hc ht h.normalization hG hb
    (by linarith [h.upper])
  exact hq.affine hl hg hc ht h.normalization hk

/-- Full distributional Ward identity on overlapping magnetic test supports. -/
theorem ward_of_splitting (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (hG : ∀ m (l : Fin m → Fin 2) (z : Config 2 m), Function.Injective z →
      G m (.inl ∘ l) z = K m l z)
    (hg : G.IsConformal (fun _ => Δ)) (hp : HasPointSplitting G Δ B)
    (ht : HasStressThreePoint G Δ) (he : HasCenterTail G Δ B)
    (hi : IsStressInsertion G Δ B T) : Ward μ Δ T :=
  he.ward hν hS h hG hg hp hi (affine_of_splitting hν hS h hG hg hp ht)

/-- With a signed center tail the magnetic kernel specifies the insertion
itself, so no separate smeared representative is required. -/
theorem ward_of_center_tail (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (hG : ∀ m (l : Fin m → Fin 2) (z : Config 2 m), Function.Injective z →
      G m (.inl ∘ l) z = K m l z)
    (hg : G.IsConformal (fun _ => Δ)) (hp : HasPointSplitting G Δ B)
    (ht : HasStressThreePoint G Δ) (he : HasCenterTail G Δ B) :
    Ward μ Δ (magneticInsertion K Δ B) :=
  ward_of_splitting hν hS h hG hg hp ht he (he.insertion hν hS h hG hg hp)

/-- In the four-spin normalization even the three-point formula follows
from the measured shear and the separated splitting identity. -/
theorem ward_of_measured_shear (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (hG : ∀ m (l : Fin m → Fin 2) (z : Config 2 m), Function.Injective z →
      G m (.inl ∘ l) z = K m l z)
    (hg : G.IsConformal (fun _ => Δ)) (hp : HasPointSplitting G Δ B)
    (hB : B ≠ 0) (hl : Tendsto (shearSquare (K 4) Δ) (𝓝[>] 0) (𝓝 B))
    (he : HasCenterTail G Δ B) : Ward μ Δ (magneticInsertion K Δ B) :=
  ward_of_center_tail hν hS h hG hg hp (threePoint_of_shear h hg (hG 4) hp hB hl) he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
