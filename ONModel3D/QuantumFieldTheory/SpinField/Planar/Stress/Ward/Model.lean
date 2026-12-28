module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Wick

/-! Kelvin reflection and the magnetic Wick estimate control the quadratic
remainder of the infinitesimal action at every magnetic point. -/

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

/-- The ordered comparison applied to the symmetrized matrix units. -/
theorem WardFlux.shellBound_of_limit (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (hG : ∀ m (l : Fin m → Fin 2) (z : Config 2 m), Function.Injective z →
      G m (.inl ∘ l) z = K m l z)
    (hg : G.IsConformal (fun _ => Δ)) (hp : HasPointSplitting G Δ B) :
    WardFlux.HasShellBound G Δ :=
  WardFlux.shellBound_of_ordered (by linarith [h.lower]) hg.stress
    (Insertion.ordered hν hS h hG hg hp)

/-- The full identity follows from a signed strain tail, first-order calibration
and the estimate on two overlapping windows, with the original limit parameters. -/
theorem ward_of_model_affine_limit (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (hG : ∀ m (l : Fin m → Fin 2) (z : Config 2 m), Function.Injective z →
      G m (.inl ∘ l) z = K m l z)
    (hg : G.IsConformal (fun _ => Δ)) (hp : HasPointSplitting G Δ B)
    (hb : HasSplitBound G Δ B) (ht : IsStressInsertion G Δ B T)
    (he : WardFlux.HasStrainTail G Δ B) (ha : WardFlux.AffineLimit G K Δ)
    (hs : WardSmallInsertion Δ T) : Ward μ Δ T :=
  ward_of_affine_limit h hg hp hb ht he ha
    (WardFlux.shellBound_of_limit hν hS h hG hg hp) hs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
