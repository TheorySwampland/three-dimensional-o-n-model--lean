module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.CubeLaw
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Phase

/-! Exact integration over unions of disjoint half-open lattice cells.
The closed cube in the channel definition differs only on a null set. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root

open MeasureTheory QFTInfra.Foundation StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin

open Critical StatisticalMechanics NonGaussian

namespace Pulse.Cell


def region (s : Finset Site) : Set (Point 2) :=
  ⋃ x ∈ s, shiftedCell (embed x)

theorem shifted_iff {x : Site} {y : Point 2} :
    y ∈ shiftedCell (embed x) ↔ nearest y = x := by
  change y - embed x ∈ cell ↔ _
  rw [← nearest_zero_iff, sub_eq_add_neg,← map_neg, nearest_add,← sub_eq_add_neg,
    sub_eq_zero]

theorem mem_region {s : Finset Site} {y : Point 2} :
    y ∈ region s ↔ nearest y ∈ s := by
  simp [region,shifted_iff]

theorem region_disjoint (s : Finset Site) :
    (s : Set Site).PairwiseDisjoint (fun x => shiftedCell (embed x)) := by
  intro x _ y _ h
  exact Set.disjoint_left.mpr fun _ hx hy =>
    h ((shifted_iff.mp hx).symm.trans (shifted_iff.mp hy))

theorem region_measurable (s : Finset Site) : MeasurableSet (region s) :=
  Finset.measurableSet_biUnion s (fun _ _ => measurableSet_shiftedCell _)

theorem shifted_mass (x : Site) : volume (shiftedCell (embed x)) = 1 := by
  have h := measurePreserving_add_right volume (-embed x)
  simpa only [shiftedCell,sub_eq_add_neg,volume_cell] using
    h.measure_preimage measurableSet_cell.nullMeasurableSet

theorem region_volume (s : Finset Site) : volume (region s) = s.card := by
  rw [region, measure_biUnion_finset (region_disjoint s)
    (fun _ _ => measurableSet_shiftedCell _)]
  simp [shifted_mass]

theorem region_mass (s : Finset Site) : volume.real (region s) = s.card := by
  rw [Measure.real_def,region_volume,ENNReal.toReal_natCast]

theorem shifted_integral (f : Point 2 → ℝ) (x : Site) :
    (∫ y in shiftedCell (embed x), f y) =
      ∫ t in Response.Cell.cube, f (Grid.embed x + t) := by
  have hs : shiftedCell (embed x) = (fun t => embed x + t) '' cell := by
    ext y
    change y - embed x ∈ cell ↔ ∃ t ∈ cell, embed x + t = y
    constructor
    · exact fun h => ⟨_,h,add_sub_cancel _ _⟩
    · rintro ⟨t,ht,rfl⟩
      simpa only [add_sub_cancel_left] using ht
  rw [hs,← Grid.Cube.offset_measure]
  exact (measurePreserving_add_left volume (embed x)).setIntegral_image_emb
    (MeasurableEquiv.addLeft (embed x)).measurableEmbedding f cell

theorem region_integral {f : Point 2 → ℝ} (hf : Integrable f) (s : Finset Site) :
    (∫ y in region s, f y) = ∑ x ∈ s, ∫ t in Response.Cell.cube, f (Grid.embed x + t) := by
  rw [region, integral_biUnion_finset s (fun x _ => measurableSet_shiftedCell (embed x))
    (region_disjoint s) (fun _ _ => hf.integrableOn)]
  exact Finset.sum_congr rfl fun x _ => shifted_integral f x

theorem square_average {f : Point 2 → ℝ} (hf : Continuous f) :
    (∫ t in Response.Cell.cube, f t) ^ 2 ≤ ∫ t in Response.Cell.cube, f t ^ 2 := by
  let a := ∫ t in Response.Cell.cube, f t
  have hi : IntegrableOn (fun t => 2 * a * f t) Response.Cell.cube :=
    ContinuousOn.integrableOn_compact Response.Cell.compact_cube
      (continuous_const.mul hf).continuousOn
  have hj : IntegrableOn (fun _ => a ^ 2) Response.Cell.cube :=
    ContinuousOn.integrableOn_compact Response.Cell.compact_cube continuousOn_const
  have hk : IntegrableOn (fun t => f t ^ 2) Response.Cell.cube :=
    ContinuousOn.integrableOn_compact Response.Cell.compact_cube (hf.pow 2).continuousOn
  have h := integral_mono (hi.sub hj) hk
    (fun t => show 2 * a * f t - a ^ 2 ≤ f t ^ 2 by nlinarith [sq_nonneg (a - f t)])
  change (∫ t in Response.Cell.cube, 2 * a * f t - a ^ 2) ≤ _ at h
  rw [integral_sub hi hj, integral_const_mul,setIntegral_const,
    Response.Cell.cube_mass,one_smul] at h
  exact le_trans (by change a ^ 2 ≤ 2 * a * a - a ^ 2; exact le_of_eq (by ring)) h

end Pulse.Cell

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root
end
