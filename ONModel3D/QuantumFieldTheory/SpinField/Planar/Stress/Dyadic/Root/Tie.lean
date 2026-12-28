module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Origin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Inversion

/-! Rounding to the nearest lattice site commutes with central inversion
away from cell faces, a null set for every invertible grid. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root

open MeasureTheory QFTInfra.Foundation StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin

theorem ae_nearest_neg : ∀ᵐ x ∂(volume : Measure (Point 2)), nearest (-x) = -nearest x := by
  have hm : ∀ᵐ x ∂offsetLaw.toMeasure, x ∈ cell := ae_restrict_mem measurableSet_cell
  have hn : ∀ᵐ x ∂(volume : Measure (Point 2)), x ∈ cell → -x ∈ cell :=
    (ae_restrict_iff' measurableSet_cell).mp (Height.offset_neg.quasiMeasurePreserving.ae hm)
  have he (i : Site) : ∀ᵐ x ∂(volume : Measure (Point 2)),
      x - embed i ∈ cell → -(x - embed i) ∈ cell :=
    (measurePreserving_sub_right volume (embed i)).quasiMeasurePreserving.ae hn
  filter_upwards [ae_all_iff.mpr he] with x hx
  have h := hx (nearest x) (phase_mem x)
  rw [← nearest_zero_iff,neg_sub,sub_eq_add_neg, add_comm,nearest_add] at h
  exact eq_neg_of_add_eq_zero_left h

theorem Frame.ae_nearest_neg (L : Frame) (i : Site) :
    ∀ᵐ ω ∂offsetLaw.toMeasure, nearest (-L.position ω i) = -nearest (L.position ω i) := by
  have h : ∀ᵐ x ∂(volume : Measure (Point 2)), nearest (-L x) = -nearest (L x) := by
    refine ae_of_ae_map (p := fun x => nearest (-x) = -nearest x) L.measurable.aemeasurable ?_
    rw [L.map_volume]
    exact Measure.ae_smul_measure Root.ae_nearest_neg _
  exact ae_restrict_of_ae ((measurePreserving_add_right volume (embed i)).quasiMeasurePreserving.ae h)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root
end
