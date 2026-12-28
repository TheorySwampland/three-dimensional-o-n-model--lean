module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Multiplicity.Identification
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Continuum.Detector
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Result

/-!
# Magnetic comparison from a radial dilation test

A candidate in the radial magnetic space need only respond to
dilation at one of two fixed magnetic points. It need not be
normalized or given by a point splitting. The same test characterizes
existence of the continuum stress tensor and supplies the visible
part of the lattice comparison.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical Scaling NonGaussian QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Filter MeasureTheory QFTInfra.Field.CorrelationFunction
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {U : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ : ℝ} {c : Fixed.Part}

namespace Insertion.Radial.Mirror

open WardFlux.Single Stress.Visible.Spin

def HasDilation (K : Kernel 2) (Δ : ℝ) (c : Fixed.Part) : Prop :=
  ∃ (hc : (magneticExtension K).IsConformal (fun _ => Δ))
    (hb : BoundedOrbit (magneticExtension K) Δ)
    (T : Family (Primary (magneticExtension K) Δ 3)),
    Covariant (angles hc hb 3) T ∧ Neutral (component c T) ∧
      pairDilation (active (magneticExtension K) Δ (values T)) ≠ 0

theorem hasDilation_of_shear (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M U K Δ)
    (hs : Fixed.Construction.shearValue K Δ ≠ 0) (c : Fixed.Part) :
    HasDilation K Δ c := by
  have hc := magneticExtension_conformal hν hS h
  have hb := boundedOrbit hν hS h (fun m l w _ => congrFun (magneticExtension_spin K m l) w) hc
  obtain ⟨W,hW,hw⟩ := reference hν hS h hc hb
    (weak_tensor hν hS h (Fixed.Construction.shearValue K Δ))
  exact ⟨hc,hb,W,hW,reference_neutral hν hS h hw c,
    (reference_pair hν hS h hs (Shear.square_tendsto hν hS h) hw).trans_ne
      (one_half_pos.trans h.lower).ne'⟩

theorem HasDilation.shear (hd : HasDilation K Δ c)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M U K Δ) (ht : Current.BoundedTwist) :
    0 < Fixed.Construction.shearValue K Δ := by
  obtain ⟨hc,hb,T,hT,hn,hp⟩ := hd
  exact lt_of_le_of_ne (Fixed.Construction.shearValue_nonneg hν hS h)
    (shear_ne_of_active_pair hν hS h ht hc hb hT hn hp).symm

end Insertion.Radial.Mirror

open Insertion.Radial.Mirror (HasDilation hasDilation_of_shear)

theorem tensor_iff_active_pair (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M U K Δ) (ht : Current.BoundedTwist)
    (c : Fixed.Part) :
    (∃ B G T, IsConformalStressTensor μ K Δ B G T) ↔ HasDilation K Δ c := by
  rw [tensor_iff_nonzero_shear hν hS h ht]
  exact ⟨fun hs => hasDilation_of_shear hν hS h hs c, fun hd => (hd.shear hν hS h ht).ne'⟩

namespace Fixed.Construction

open Displacement.Report (SingleBox)

theorem comparison_of_active_pair (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M U K Δ) (ht : Current.BoundedTwist)
    (hs : SingleBox ν) (hi : ∀ p, Gap.ClosedAt ν (Gap.magneticTests z) p 3)
    (hd : HasDilation K Δ c) : MagneticComparison ν z K Δ :=
  ⟨hi,Gap.Visitor.visible hν hS h ht hs (hd.shear hν hS h ht).ne'⟩

theorem comparison_iff_active_pair (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M U K Δ) (ht : Current.BoundedTwist)
    (hs : SingleBox ν) (hn : ∃ p, ¬ Gap.ZeroAt p 3) (c : Part) :
    MagneticComparison ν z K Δ ↔
      (∀ p, Gap.ClosedAt ν (Gap.magneticTests z) p 3) ∧ HasDilation K Δ c :=
  ⟨fun ha => ⟨ha.closed,hasDilation_of_shear hν hS h (ha.positive hν hS h hn).ne' c⟩,
    fun ha => comparison_of_active_pair hν hS h ht hs ha.1 ha.2⟩

theorem constant_of_active_pair (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M U K Δ) (ht : Current.BoundedTwist)
    (hs : SingleBox ν) (hi : ∀ p, Gap.ClosedAt ν (Gap.magneticTests z) p 3)
    (hd : HasDilation K Δ c) {Q : Response.Microscopic} (hq : CellResponse ν z Q) :
    ∃ B G T D l, IsLatticeStressTensor ν S z μ K Δ B G T D ∧
      HasConstantNormalization ν S z Δ B G T D l :=
  constant_of_magnetic_comparison hν hS h ht
    (comparison_of_active_pair hν hS h ht hs hi hd) hq

end Fixed.Construction

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
