module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Bare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Magnetic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Contact.Twist
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Small
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Residual

/-!
# The lattice tensor from the two local comparison principles

All occurrences of the magnetic law, scaling dimension and field unit
refer to the supplied limit. In particular, the reference word, the
center insertion and the radial amplitude are functions of the input
and of the fixed calibration.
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

/-- The shear amplitude is a fixed number determined by the magnetic
four-point function. -/
def shearValue (K : Kernel 2) (Δ : ℝ) : ℝ :=
  sInf (shearSquare (K 4) Δ '' Set.Ioo 0 1)

theorem shearValue_nonneg (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) : 0 ≤ shearValue K Δ := by
  refine ge_of_tendsto (Shear.square_tendsto hν hS h) ?_
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
  exact Shear.square_nonneg (magneticExtension_conformal hν hS h)
    (fun l x _ => congrFun (magneticExtension_spin K 4 l) x) ht.1 ht.2

/-- Closure of the invisible part at cubic order and visibility of the
remaining component on some interval above three. The test is linear
in the bare six-pair splitting and does not depend on the shear value. -/
structure MagneticComparison (ν : ProbabilityMeasure (SpinConfiguration 2))
    (z : Spacing → Spacing) (K : Kernel 2) (Δ : ℝ) : Prop where
  closed : ∀ c, Gap.ClosedAt ν (Gap.magneticTests z) c 3
  visible : ∀ c, ∃ p, 3 < p ∧ Gap.Visible ν z (Gap.bareProbe K Δ) c p

theorem MagneticComparison.bounds (ha : MagneticComparison ν z K Δ)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (hB : shearValue K Δ ≠ 0) :
    ∃ R₀ : ℕ+, ∀ base : Part → ℕ+, (∀ c, R₀ ≤ base c) →
      ∃ D, D.base = base ∧ TemplateBounds ν z Δ (shearValue K Δ) D := by
  have hb := Shear.square_tendsto hν hS h
  refine bounds_of_four hν hS h ht hB hb (Inversion.highModes hν hS h) ha.closed ?_
  intro c
  obtain ⟨p, hp, hv⟩ := ha.visible c
  exact Gap.identified_of_single hν hS h (Gap.single_of_magnetic hν hS h hB hb)
    (predictionComparison ht) (Shell.initial hν hS h ht c) (ha.closed c)
    ⟨p, hp, hv.calibrated hν hS h hB⟩

theorem TemplateBounds.centerTail (hd : TemplateBounds ν z Δ B D)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (hg : SeparatedStress ν z K Δ B D G) : HasCenterTail G Δ B := by
  obtain ⟨_, _, _, hε, hf, _, hs⟩ := hd.estimates
  exact (latticeCenterTail_of_twist hν hS h hd.calibrated hε hf hs ht).continuum
    hν hS h hd.calibrated hg.magnetization

/-- Once the translation charge acts on the magnetic multiplet, both
the arbitrary-overlap Ward formula and lattice convergence follow. -/
theorem TemplateBounds.lattice (hd : TemplateBounds ν z Δ B D)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (hg : SeparatedStress ν z K Δ B D G)
    {P : Matrix (Fin 2) (Fin 2) ℝ} (hp : WardFlux.TranslationForm G K P) :
    IsLatticeStressTensor ν S z μ K Δ B G (magneticInsertion K Δ B) D := by
  have he := hd.centerTail hν hS h ht hg
  have hi := he.insertion hν hS h hg.magnetization hg.conformal hg.splitting
  have hw := ward_of_fusion hν hS h hg.magnetization hg.conformal hg.splitting hg.threePoint
    he (Fusion.magnetic_of_conformal hν hS h) hp
    (he.wardSmall hν hS h hg.magnetization hg.conformal hg.splitting hi)
  have hT := tensor_of_splitting h hg.magnetization hg.conformal hg.splitting hi hw
  obtain ⟨_, _, _, hε, hf, _, hs⟩ := hd.estimates
  exact lattice_of_twist hν hS h hd.calibrated hε hf hs ht hT hg.separated

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
