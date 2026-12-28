module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.WeightedColor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Standard

/-! # The grid is an internal scalar before either cubic projection -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Grid

open Critical Critical.Interaction NonGaussian MeasureTheory Filter
open StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation (signedPermutation)
open scoped Topology

variable {ν : Law} {I : Type} [Fintype I]

theorem root_rotate (hν : IsFreeBoundaryState betaChi ν)
    {T : Table I} (hT : ColorCovariant T) (M : ℝ) (c : Part)
    (O : SpinSpace 2 ≃ₗᵢ[ℝ] SpinSpace 2) (σ : SpinConfiguration 2) :
    root ν M c T (rotateConfig O σ) = root ν M c T σ :=
  Response.Root.root_rotate hν hT M
    (fun n i b => Chain.weight n (polarization c) (T.pos ∘ i) b) O σ

theorem Net.scalars_internalAverage (hν : IsFreeBoundaryState betaChi ν)
    (W : Window) (H : Marks) (k : ℕ) (ℓ M K : ℝ) (c : Part) :
    let P := Net.plan W ν H k ℓ M
    internalAverage (P.scalars ν ℓ M K c) = P.scalars ν ℓ M K c :=
  Response.Root.raw_internalAverage hν (Net.table_color W ν H k ℓ M) ℓ M K
    (Net.law H) (fun ω n i b => Chain.weight n (polarization c)
      ((Net.table W ν H k ℓ M ω).pos ∘ i) b)

theorem gaussian_project (hν : IsFreeBoundaryState betaChi ν) {k : ℕ}
    (hk : 4 ≤ (k : ℝ)) (D ℓ M : ℝ) (c : Part) :
    (fun σ => contraction (polarization c) (gaussian ν k hk D ℓ M σ)) =
      project c ((Net.plan (Window.standard k hk) ν (heights k D) k ℓ M).scalars
        ν ℓ M ((k : ℝ) ^ 3) c) := by
  rw [gaussian_contraction, Net.scalars_internalAverage hν]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Grid
end
