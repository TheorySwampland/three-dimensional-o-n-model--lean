module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Multiplet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Strain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Converse

/-! From the low magnetic multiplet and the signed center tail to the Ward
identity on arbitrary compact windows. No charge coefficient is prescribed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation Filter MeasureTheory
open scoped Topology

open Critical.Interaction Scaling NonGaussian QFTInfra.CFT QFTInfra.Field.CorrelationFunction

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ B : ℝ}
    {G : ScalarStressKernel 2 (Fin 2)}
    {P D : Matrix (Fin 2) (Fin 2) ℝ}

open WardFlux

/-- Three-point calibration fixes both first-order charges. All data refer
to the given magnetic scaling limit, including the contact insertion. -/
theorem ward_of_multiplet (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (hG : ∀ m (l : Fin m → Fin 2) (z : Config 2 m), Function.Injective z →
      G m (.inl ∘ l) z = K m l z)
    (hg : G.IsConformal (fun _ => Δ)) (hp : HasPointSplitting G Δ B)
    (ht : HasStressThreePoint G Δ) (he : HasCenterTail G Δ B)
    (ha : ActsOnMultiplet G K P D) (hr : RotationLimit G) (hs : ShearLimit G)
    (hw : WardSmallInsertion Δ (magneticInsertion K Δ B)) :
    Ward μ Δ (magneticInsertion K Δ B) := by
  have hk : MagneticSmooth K := fun n l x hx => (h.analytic n l x hx).contDiffAt
  have hc := ha.calibration hg ht h.normalization hk (by linarith [h.lower]) hr
  exact ward_of_model_affine_limit hν hS h hG hg hp (hp.bound hg)
    (he.insertion hν hS h hG hg hp) he.strainTail (hc.affine_limit hs hg hk) hw

/-- The same conclusion from the four-spin shear calibration alone. -/
theorem ward_of_shear_multiplet (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (hG : ∀ m (l : Fin m → Fin 2) (z : Config 2 m), Function.Injective z →
      G m (.inl ∘ l) z = K m l z)
    (hg : G.IsConformal (fun _ => Δ)) (hp : HasPointSplitting G Δ B)
    (hB : B ≠ 0) (hl : Tendsto (shearSquare (K 4) Δ) (𝓝[>] 0) (𝓝 B))
    (he : HasCenterTail G Δ B)
    (ha : ActsOnMultiplet G K P D) (hr : RotationLimit G) (hs : ShearLimit G)
    (hw : WardSmallInsertion Δ (magneticInsertion K Δ B)) :
    Ward μ Δ (magneticInsertion K Δ B) :=
  ward_of_multiplet hν hS h hG hg hp
    (threePoint_of_shear h hg (hG 4) hp hB hl) he ha hr hs hw

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
