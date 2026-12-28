module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Local.Ward
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Constant
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Mesh.Result

/-! The same microscopic network supplies both norm estimates and the
two-window Ward test used for constant normalization. The kernel and
magnetic normalization remain those of the given scaling limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open NonGaussian Displacement QFTInfra.Field.CorrelationFunction
open scoped Topology


variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ : ℝ} {U : Network}
    {α κ A C γ c H q J p a₀ a₁ C₀ C₁ : ℝ}

/-- The comparison of meshes and the expansion in a single mesh
refer to the same network and the same state. -/
theorem RootBound.cellResponse
    (hb : RootBound ν U (reportScale α κ) A C γ c H q)
    (hl : LocalBound ν U (reportScale α κ) A C J p)
    (hw : Response.Local.Expansion ν z (physical U (reportScale α κ) A) (reportScale α κ) A)
    (hs : Parameters α κ) (hA : 1 < A) (hC : 0 < C)
    (hγ : 1 < A * γ) (hc : 0 < c) (hH : 0 < H) (hq : 0 ≤ q)
    (hJ : 0 < J) (hp : 0 ≤ p)
    (ho : OddGain ν a₀ C₀) (he : EvenGain ν a₁ C₁)
    (ha₀ : 0 < a₀) (ha₁ : 0 < a₁) (h₀ : 0 < C₀) (h₁ : 0 < C₁)
    (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist) (hd : Shell.Detects ν)
    (hS : IsRawField S) (h : IsConformalScalingLimit ν S z μ M W K Δ) :
    CellResponse ν z (physical U (reportScale α κ) A) := by
  obtain ⟨hresp, hm, hcub⟩ := hb.realization hl hs (zero_le_one.trans hA.le) hC
    hγ hc hH hq hJ hp ho he ha₀ ha₁ h₀ h₁ hν ht hd
  have hh := reportScale_bound hs.alpha hs.kappa
  have hw' := hw.smoothed hν (wall_of_twist hν ht) (spin_of_twist hν hS h ht)
    hh hs.length hA ht hd ho he ha₀ ha₁ h₀ h₁
  exact ⟨hcub, hresp, hw'.cell hν hS h.convergence hh hm⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh
end
