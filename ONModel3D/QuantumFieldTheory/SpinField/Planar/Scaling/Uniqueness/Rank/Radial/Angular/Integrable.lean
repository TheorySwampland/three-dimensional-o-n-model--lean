module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Twin

import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Pencil.Price.Ball

/-! Integrate the radial singularity in the difference variable.
For two windows the same change of variables works on the product
space, where the two singular factors separate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular

open MeasureTheory QFTInfra.Foundation Stress.Geometry
open scoped Pointwise

variable {Δ : ℝ}

private theorem difference {E : Type*} [NormedAddCommGroup E] [ProperSpace E] [SecondCountableTopology E]
    [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]
    {f : E → ℝ} {X D : Set E} (hx : IsCompact X) (hf : IntegrableOn f D)
    (hs : ∀ x ∈ X, ∀ y ∈ X, x - y ∈ D) :
    IntegrableOn (fun p : E × E => f (p.1 - p.2)) (X ×ˢ X) := by
  have h : IntegrableOn (fun p : E × E => f p.1) (D ×ˢ X) (volume.prod volume) := by
    let : IsFiniteMeasure (volume.restrict X) := isFiniteMeasure_restrict.mpr hx.measure_lt_top.ne
    rw [IntegrableOn,← Measure.prod_restrict]
    exact hf.comp_fst _
  let e := fun p : E × E => (p.1 - p.2,p.2)
  have he : MeasurableEmbedding e := by
    apply (show Continuous e from continuous_fst.sub continuous_snd |>.prodMk continuous_snd).measurableEmbedding
    rintro ⟨x,y⟩ ⟨z,w⟩ hzw
    obtain ⟨hxz,rfl⟩ := Prod.mk.inj hzw
    exact Prod.ext (sub_left_injective hxz) rfl
  rw [Measure.volume_eq_prod]
  refine IntegrableOn.mono_set
    (((measurePreserving_sub_prod volume volume).integrableOn_comp_preimage he).mpr h) ?_
  exact fun p hp => ⟨hs _ hp.1 _ hp.2,hp.2⟩

private theorem radial_integrable (hd : 0 < Δ) (hu : Δ ≤ 3/4)
    {X : Set (Point 2)} (hx : IsCompact X) :
    IntegrableOn (fun u => 1 + radius u ^ (-2 * Δ)) X := by
  have h := FirstZero.Pencil.locally_integrable_power hd (by linarith)
  exact (integrableOn_const hx.measure_lt_top.ne).add (h.integrableOn_isCompact hx)

private theorem compact_gap {X : Set (Point 2)} (hx : IsCompact X) :
    IsCompact (X - X) := by
  change IsCompact (Set.image2 (· - ·) X X)
  rw [← Set.image_prod]
  exact (hx.prod hx).image (continuous_fst.sub continuous_snd)

theorem cross_integrable (hd : 0 < Δ) (hu : Δ ≤ 3/4) (X : Set (Point 2)) (hx : IsCompact X) :
    IntegrableOn (fun p : Point 2 × Point 2 => cross Δ p.1 p.2) (X ×ˢ X) :=
  difference hx (radial_integrable hd hu (compact_gap hx)) fun _ hx' _ hy' =>
    Set.sub_mem_sub hx' hy'

theorem pair_integrable (hd : 0 < Δ) (hu : Δ ≤ 3/4) (X Y : Set (Point 2))
    (hx : IsCompact X) (hy : IsCompact Y) :
    IntegrableOn (fun p : (Point 2 × Point 2) × (Point 2 × Point 2) =>
      cross Δ p.1.1 p.2.1 * cross Δ p.1.2 p.2.2) ((X ×ˢ Y) ×ˢ (X ×ˢ Y)) := by
  let : Measure.IsAddHaarMeasure (volume : Measure (Point 2 × Point 2)) :=
    Measure.prod.instIsAddHaarMeasure (volume : Measure (Point 2)) (volume : Measure (Point 2))
  have hi := (radial_integrable hd hu (compact_gap hx)).mul_prod (radial_integrable hd hu (compact_gap hy))
  rw [Measure.prod_restrict,← Measure.volume_eq_prod] at hi
  exact difference (hx.prod hy) hi fun _ ha _ hb =>
    ⟨Set.sub_mem_sub ha.1 hb.1,Set.sub_mem_sub ha.2 hb.2⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular
end
