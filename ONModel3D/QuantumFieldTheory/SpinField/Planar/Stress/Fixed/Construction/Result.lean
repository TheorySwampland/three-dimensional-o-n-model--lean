module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Realization
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Result

/-!
# The fixed lattice realization at the prescribed magnetic limit

The magnetic and microscopic inputs are made before any choice of
radii. There is no supplementary assumption about translations,
boundary flux, angular modes or a continuum stress kernel.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open scoped Topology ContDiff

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ B : ℝ}
    {G : ScalarStressKernel 2 (Fin 2)} {T : Insertion} {D : Calibration}

variable {Q : Response.Microscopic}

theorem SeparatedStress.tensor (hg : SeparatedStress ν z K Δ B D G)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (he : HasCenterTail G Δ B) (hi : IsStressInsertion G Δ B T) :
    IsConformalStressTensor μ K Δ B G T :=
  tensor_of_splitting h hg.magnetization hg.conformal hg.splitting hi
    (ward_of_splitting hν hS h hg.magnetization hg.conformal hg.splitting hg.threePoint he hi)

theorem TemplateBounds.tensor (hd : TemplateBounds ν z Δ B D)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (hg : SeparatedStress ν z K Δ B D G) :
    IsLatticeStressTensor ν S z μ K Δ B G (magneticInsertion K Δ B) D := by
  obtain ⟨hi, hl⟩ := hd.limits hν hS h ht hg
  exact lattice_of_limits h (hg.tensor hν hS h (hd.centerTail hν hS h ht hg) hi)
    hd.calibrated hl

/-- Any two sufficiently large fixed radii give a realization. The
normalizing constants depend on this choice, while the shear and
the overlapping insertion are determined by the magnetic field. -/
theorem MagneticComparison.fixed_radii (ha : MagneticComparison ν z K Δ)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (hq : CellResponse ν z Q) :
    ∃ R₀ : ℕ+, ∀ base : Part → ℕ+, (∀ c, R₀ ≤ base c) →
      ∃ D l, let B := shearValue K Δ
             let G := referenceKernel ν Δ B z D
             let T := magneticInsertion K Δ B
             D.base = base ∧ IsLatticeStressTensor ν S z μ K Δ B G T D ∧
               HasConstantNormalization ν S z Δ B G T D l := by
  obtain ⟨R, hR⟩ := ha.readings hν hS h ht hq
  refine ⟨R, fun base hb => ?_⟩
  obtain ⟨D, he, hd, hg, _⟩ := hR base hb
  have hL := hd.tensor hν hS h ht hg
  obtain ⟨ε, C, _, hε, hf, hm, _⟩ := hd.estimates
  obtain ⟨l, hl, _⟩ := hq.normalize hν hS h ht hL (fun c => ⟨ε, C, hε, hf c, hm c⟩)
  exact ⟨D, l, he, hL, hl⟩

/-- This sufficient criterion produces all witnesses of the constant
normalization for the exact magnetic scaling data supplied. -/
theorem constant_of_magnetic_comparison (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (ht : Current.BoundedTwist) (ha : MagneticComparison ν z K Δ)
    (hq : CellResponse ν z Q) :
    ∃ (B : ℝ) (G : ScalarStressKernel 2 (Fin 2)) (T : Insertion) (D : Calibration)
      (l : Part → ℝ), IsLatticeStressTensor ν S z μ K Δ B G T D ∧
        HasConstantNormalization ν S z Δ B G T D l := by
  obtain ⟨R, hR⟩ := ha.fixed_radii hν hS h ht hq
  obtain ⟨D, l, _, hL, hl⟩ := hR (fun _ => R) (fun _ => le_rfl)
  exact ⟨_, _, _, D, l, hL, hl⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
