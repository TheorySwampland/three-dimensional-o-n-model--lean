module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Color

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Root.Definition

/-! # Internal symmetry for any geometric chain coefficient -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Root

open Critical Critical.Interaction NonGaussian MeasureTheory Filter
open StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation (signedPermutation)
open scoped Topology

open Mesh.Grid
open scoped ENNReal

variable {I : Type} [Fintype I] {T : Table I} {ν : Law}

local notation "Rotation" => SpinSpace 2 ≃ₗᵢ[ℝ] SpinSpace 2

theorem root_rotate (hν : IsFreeBoundaryState betaChi ν) (hT : ColorCovariant T)
    (M : ℝ) (w : Weight I) (O : Rotation) (σ : SpinConfiguration 2) :
    root ν M w T (rotateConfig O σ) = root ν M w T σ := by
  unfold root
  conv_lhs => rw [← (Posterior.noise_turn I O).integral_comp']
  refine integral_congr_ae (.of_forall fun ξ => ?_)
  simp only [strain, chain, Posterior.mixed_report_turn hν O (hT.signal O) (hT.velocity O) σ ξ]

theorem centered_rotate (hν : IsFreeBoundaryState betaChi ν) (hT : ColorCovariant T)
    (M : ℝ) (w : Weight I) (O : Rotation) (σ : SpinConfiguration 2) :
    centered ν (root ν M w T) (rotateConfig O σ) = centered ν (root ν M w T) σ := by
  rw [centered, centered, root_rotate hν hT]

variable {Ω : Type} [MeasurableSpace Ω] {D : Ω → Table I}

theorem raw_rotate (hν : IsFreeBoundaryState betaChi ν) (hT : ∀ ω, ColorCovariant (D ω))
    (ℓ M K : ℝ) (π : ProbabilityMeasure Ω) (V : Ω → Weight I)
    (O : Rotation) (σ : SpinConfiguration 2) :
    raw ν ℓ M K π D V (rotateConfig O σ) = raw ν ℓ M K π D V σ := by
  simp only [raw, centered_rotate hν (hT _)]

theorem raw_internalAverage (hν : IsFreeBoundaryState betaChi ν)
    (hT : ∀ ω, ColorCovariant (D ω)) (ℓ M K : ℝ)
    (π : ProbabilityMeasure Ω) (V : Ω → Weight I) :
    internalAverage (raw ν ℓ M K π D V) = raw ν ℓ M K π D V := by
  funext σ
  simp only [internalAverage, raw_rotate hν hT, integral_const, probReal_univ, one_smul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Root
end
