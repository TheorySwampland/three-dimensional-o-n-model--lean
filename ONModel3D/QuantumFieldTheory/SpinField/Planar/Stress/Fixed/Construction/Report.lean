module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Canonical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Class.Reduction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Nine
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Annulus.Realization
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law.Tensor.Annulus
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Visitor.Elimination

/-!
# The lattice realization from local observation estimates

Take the magnetic shear from the two-window response. Only after
proving its positivity do we identify the visible sector and close
the invisible one. The same local estimate also supplies a microscopic
response sequence for the two normalization factors.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Scaling NonGaussian MeasureTheory Filter QFTInfra.Field.CorrelationFunction
open scoped Topology ContDiff

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ B B' : ℝ}
    {G G' : ScalarStressKernel 2 (Fin 2)} {T T' : Insertion} {D : Calibration} {l : Part → ℝ}

open Displacement (NineStep)
open Displacement.Report (SingleBox)

/-- The observation family is chosen separately for each tolerance.
It works for all sufficiently fine angular grids. -/
def LocalReports (ν : ProbabilityMeasure (SpinConfiguration 2)) : Prop :=
  ∀ ξ : ℝ, 0 < ξ → ∃ m D : ℝ, 100 ≤ m ∧ 0 < D ∧ D ≤ m ∧
    ∀ᶠ k : ℕ in atTop, ∀ hk : 4 ≤ (k:ℝ),
      Mesh.Root.Block.LocalEstimate ν k (Mesh.Grid.Window.standard k hk) D m ξ

theorem comparison_of_realizations (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (hs : SingleBox ν) (hb : shearValue K Δ ≠ 0)
    (hr : ∀ c, Gap.Class.Realizes ν z c Δ (shearValue K Δ)) :
    MagneticComparison ν z K Δ := by
  have hp := Gap.Screen.pairTest hν hS h ht hs
  exact ⟨fun c => (hr c).closedAt hν hS h ht hs hp,
    Gap.Visitor.visible hν hS h ht hs hb⟩

theorem LocalReports.data (he : LocalReports ν)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (hs : SingleBox ν)
    (hr : shearValue K Δ ≠ 0 → ∀ c, Gap.Class.Realizes ν z c Δ (shearValue K Δ)) :
    MagneticComparison ν z K Δ ∧ ∃ Q, CellResponse ν z Q := by
  have hb : 0 < shearValue K Δ :=
    (Shear.Net.Law.tensor_of_standard hν hS h ht he).1
  exact ⟨comparison_of_realizations hν hS h ht hs hb.ne' (hr hb.ne'),
    Response.Root.cell_of_standard hν ht hS h hs he⟩

theorem LocalReports.common (he : LocalReports ν)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (hs : SingleBox ν)
    (hr : shearValue K Δ ≠ 0 → ∀ c, Gap.Class.Realizes ν z c Δ (shearValue K Δ)) :
    let B := shearValue K Δ
    let G := Multiple.kernel ν z Δ B
    let T := magneticInsertion K Δ B
    IsConformalStressTensor μ K Δ B G T ∧
      ∃ R₀ : ℕ+, ∀ base : Part → ℕ+, (∀ c, R₀ ≤ base c) →
        ∃ (D : Calibration) (l : Part → ℝ), D.base = base ∧
          IsLatticeStressTensor ν S z μ K Δ B G T D ∧
            HasConstantNormalization ν S z Δ B G T D l := by
  obtain ⟨ha, Q, hq⟩ := he.data hν hS h ht hs hr
  exact ha.common hν hS h ht hq

theorem LocalReports.constant (he : LocalReports ν)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (hs : NineStep hν)
    (hr : shearValue K Δ ≠ 0 → ∀ c, Gap.Class.Realizes ν z c Δ (shearValue K Δ)) :
    ∃ B G T D l, IsLatticeStressTensor ν S z μ K Δ B G T D ∧
      HasConstantNormalization ν S z Δ B G T D l := by
  obtain ⟨_, R, hR⟩ := he.common hν hS h ht (hs.singleBox hS h) hr
  obtain ⟨D, l, _, hd⟩ := hR (fun _ => R) (fun _ => le_rfl)
  exact ⟨_, _, _, D, l, hd⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
