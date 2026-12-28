module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Move
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Tie

/-! Reflect both nets and their independent marks around the origin
cell. Only the rounding convention requires an almost-everywhere statement. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root

open MeasureTheory QFTInfra.Foundation StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin

namespace Nets

def flip (ω : Sample) : Sample :=
  (ω.1,Height.orderedFlip ω.2.1,Height.orderedFlip ω.2.2)

def reverse : Label ≃ Label := relabel fun _ => Equiv.neg Site

theorem preserving_flip : MeasurePreserving flip law.toMeasure law.toMeasure :=
  (MeasurePreserving.id _).prod (Height.preserving_orderedFlip.prod Height.preserving_orderedFlip)

theorem side_flip (ω : Sample) (b : Bool) : side (flip ω) b = Height.orderedFlip (side ω b) := by
  cases b <;> rfl

theorem priority_flip (ω : Sample) (i : Label) :
    priority (flip ω) (reverse i) = priority ω i := by
  change ((side (flip ω) i.1).2 (-i.2)).val = _
  rw [side_flip, Height.orderedFlip_priority]
  rfl

variable (N : Nets)

theorem point_flip (ω : Sample) (i : Label) : N.point (flip ω) (reverse i) = -N.point ω i := by
  change (N.frame ω.1 i.1).position (side (flip ω) i.1).1.1 (-i.2) = _
  rw [side_flip]
  change N.frame ω.1 i.1 (-(side ω i.1).1.1 + embed (-i.2)) =
    -N.frame ω.1 i.1 ((side ω i.1).1.1 + embed i.2)
  rw [map_neg, ← neg_add, map_neg]

theorem height_flip (ω : Sample) (i : Label) :
    N.height (flip ω) (reverse i) = N.height ω i := by
  change Height.level N.k N.D (side (flip ω) i.1).1.2 (-i.2) = _
  rw [side_flip,Height.orderedFlip_level]
  rfl

theorem measurable_point (i : Label) : Measurable (fun ω => N.point ω i) :=
  (Grid.continuous_turn.measurable.comp
    (measurable_fst.prodMk (((preserving_side i.1).measurable.fst.fst).add (measurable_const (a := embed i.2))))).const_smul (N.length i.1 / N.k)

theorem measurable_anchor (i : Label) : Measurable (fun ω => N.anchor ω i) :=
  measurable_nearest.comp (N.measurable_point i)

theorem anchor_flip :
    ∀ᵐ ω ∂law.toMeasure, ∀ i, N.anchor (flip ω) (reverse i) = -N.anchor ω i := by
  refine ae_all_iff.mpr fun i => ?_
  have hm : MeasurableSet {ω | N.anchor (flip ω) (reverse i) = -N.anchor ω i} :=
    measurableSet_eq_fun ((N.measurable_anchor (reverse i)).comp preserving_flip.measurable)
      (N.measurable_anchor i).neg
  refine (Measure.ae_prod_iff_ae_ae
    (μ := (uniformGroup 3).toMeasure)
    (ν := (Height.orderedLaw.prod Height.orderedLaw).toMeasure)
    (p := fun ω => N.anchor (flip ω) (reverse i) = -N.anchor ω i) hm).mpr ?_
  refine .of_forall fun g => ?_
  have hs : MeasurePreserving (fun p => side (g,p) i.1)
      (Height.orderedLaw.prod Height.orderedLaw).toMeasure Height.orderedLaw.toMeasure := by
    cases i with
    | mk b j => cases b
                · exact measurePreserving_fst
                · exact measurePreserving_snd
  have ho : MeasurePreserving (fun p : Height.Ordered => p.1.1)
      Height.orderedLaw.toMeasure offsetLaw.toMeasure :=
    measurePreserving_fst.comp measurePreserving_fst
  have h := (ho.comp hs).quasiMeasurePreserving.ae
    ((N.frame g i.1).ae_nearest_neg i.2)
  filter_upwards [h] with p hp
  rw [anchor, point_flip]
  exact hp

end Nets

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root
end
