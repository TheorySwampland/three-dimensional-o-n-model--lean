module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Selected

/-! # Palm law of one selected side of the two-grid plan

The intensity of the selected side is constant in the common Haar
orientation. The other grid, its heights and its priorities stay
unchanged, and the selected offset becomes a physical cell offset. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Nets

open MeasureTheory QFTInfra.Foundation StatisticalMechanics.PhaseDiagram

variable (N : Nets)

theorem single_origin (g : SpinGroup 3) (b : Bool) :
    Palm (Height.orderedLaw.toMeasure.prod Height.orderedLaw.toMeasure)
      (fun p => N.single (g,p) 0 b) ((N.k : ℝ)^3 * (N.length b)⁻¹^3)
      (Height.orderedLaw.prod Height.orderedLaw)
      (fun p => (N.record b ((g,p.1),(b,p.2))).2) := by
  have h := Height.ordered_origin_law (N.wide_frame g b) N.k N.D
  have he : (N.frame g b).intensity = (N.k : ℝ)^3 * (N.length b)⁻¹^3 :=
    Frame.net_intensity N.k (N.length b) N.k_pos (N.length_pos b) g
  rw [he] at h
  cases b
  · exact h.product Height.orderedLaw
  · exact h.product_left Height.orderedLaw

theorem originLaw (b : Bool) :
    Palm law.toMeasure (fun ω => (N.labels ω 0).filter fun i => i.1 = b)
      ((N.k : ℝ)^3 * (N.length b)⁻¹^3) law (N.record b) := by
  have ht : Measurable (fun p : Sample × Site => (p.1,(b,p.2))) :=
    measurable_fst.prodMk (measurable_const.prodMk measurable_snd)
  have hp : 0 < (N.k : ℝ)^3 * (N.length b)⁻¹^3 :=
    mul_pos (pow_pos (Nat.cast_pos.mpr N.k_pos) _) (pow_pos (inv_pos.mpr (N.length_pos b)) _)
  have hs := Palm.fiber (uniformGroup 3)
    (fun g p => N.single (g,p) 0 b)
    (fun g p => (N.record b ((g,p.1),(b,p.2))).2)
    (fun g => N.single_origin g b) hp (N.measurable_single b 0)
    (measurable_fst.fst.prodMk (((N.measurable_record b).comp ht).snd))
  refine hs.tag (tag b) _ (fun ω => N.select_labels ω 0 b)
    (N.measurable_selection b 0) (N.measurable_record b) ?_
  intro ω i
  exact Prod.ext (N.record_group b ω (b,i)) rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Nets
end
