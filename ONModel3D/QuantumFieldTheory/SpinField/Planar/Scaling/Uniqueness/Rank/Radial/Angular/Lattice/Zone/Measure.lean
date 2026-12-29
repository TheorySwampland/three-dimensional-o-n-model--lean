module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Lattice.Zone.Definition
import Mathlib.MeasureTheory.Integral.Prod

/-! # Parameter measures for packets on separated supports

All collision tests are made in the ambient space before passing to
the subtype. Thus the two integrations may be compared without any
regularity requirement on the values on the discarded diagonals. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Lattice.Zone

open Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT

variable (Z : Zone)

/-- One location in each of the two supports. -/
def single : Measure ↥Z.site := volume.comap Subtype.val

/-- Two admissible pairs of locations, omitting same-side collisions. -/
def double : Measure ↥Z.clear := volume.comap Subtype.val

instance : IsFiniteMeasure Z.single := by
  constructor
  rw [single, (MeasurableEmbedding.subtypeVal Z.site_compact.measurableSet).comap_apply,
    Set.image_univ, Subtype.range_coe]
  exact Z.site_compact.measure_lt_top

instance : IsFiniteMeasure Z.double := by
  constructor
  rw [double, (MeasurableEmbedding.subtypeVal Z.clear_measurable).comap_apply,
    Set.image_univ, Subtype.range_coe]
  exact lt_of_le_of_lt (measure_mono Set.inter_subset_left) Z.square_compact.measure_lt_top

theorem single_map :
    Z.single.map Subtype.val = volume.restrict Z.site := by
  rw [single, (MeasurableEmbedding.subtypeVal Z.site_compact.measurableSet).map_comap,
    Subtype.range_coe]

theorem double_map :
    Z.double.map Subtype.val = volume.restrict Z.clear := by
  rw [double, (MeasurableEmbedding.subtypeVal Z.clear_measurable).map_comap,
    Subtype.range_coe]

variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]

theorem first (F : Location → H) :
    (∫ p, F p.val ∂Z.single) = ∫ p in Z.site, F p := by
  rw [← Z.single_map]
  exact ((MeasurableEmbedding.subtypeVal Z.site_compact.measurableSet).integral_map F).symm

theorem second (F : Location × Location → H) :
    (∫ u, F u.val ∂Z.double) = ∫ u in Z.clear, F u := by
  rw [← Z.double_map]
  exact ((MeasurableEmbedding.subtypeVal Z.clear_measurable).integral_map F).symm

omit [NormedSpace ℝ H] in
theorem integrable_single (F : Location → H) :
    IntegrableOn F Z.site ↔ Integrable (fun p => F p.val) Z.single := by
  rw [IntegrableOn, ← Z.single_map]
  exact (MeasurableEmbedding.subtypeVal Z.site_compact.measurableSet).integrable_map_iff

omit [NormedSpace ℝ H] in
theorem integrable_double (F : Location × Location → H) :
    IntegrableOn F Z.clear ↔ Integrable (fun u => F u.val) Z.double := by
  rw [IntegrableOn, ← Z.double_map]
  exact (MeasurableEmbedding.subtypeVal Z.clear_measurable).integrable_map_iff

private theorem apart_full : ∀ᵐ u : Location × Location, Angular.Apart u := by
  rw [Measure.volume_eq_prod Location Location]
  apply (Measure.ae_prod_iff_ae_ae open_apart.measurableSet).mpr
  refine .of_forall fun x => ?_
  rw [Measure.volume_eq_prod (Point 2) (Point 2)]
  apply (Measure.ae_prod_iff_ae_ae (p := fun y => Angular.Apart (x,y))
    (open_apart.measurableSet.preimage (measurable_const.prodMk measurable_id))).mpr
  have hn (p : Point 2) : ∀ᵐ q : Point 2, p ≠ q := by
    rw [ae_iff]
    refine measure_mono_null ?_ (measure_singleton p)
    exact fun q h => (not_not.mp h).symm
  filter_upwards [hn x.1] with y hy
  filter_upwards [hn x.2] with z hz
  exact ⟨hy,hz⟩

theorem clear_ae : Z.clear =ᵐ[volume] Z.square := by
  filter_upwards [apart_full] with u hu
  exact and_iff_left hu

theorem reduce (F : Location × Location → H) :
    (∫ z, F (z.1.val,z.2.val) ∂Z.single.prod Z.single) =
      ∫ u, F u.val ∂Z.double := by
  have he := MeasurableEmbedding.subtypeVal Z.site_compact.measurableSet
  rw [Z.second, Measure.restrict_congr_set Z.clear_ae, square,
    Measure.volume_eq_prod Location Location, ← Measure.prod_restrict, ← Z.single_map,
    Measure.map_prod_map _ _ he.measurable he.measurable, (he.prodMap he).integral_map]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Lattice.Zone
end
