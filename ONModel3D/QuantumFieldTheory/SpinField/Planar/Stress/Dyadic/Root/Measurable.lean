module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Gate

/-! Joint measurability of a clipped table and its spin reading. First
freeze the finite label set. The random set is then a countable choice. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root

open MeasureTheory QFTInfra.Foundation StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin

namespace Nets

variable (N : Nets) (W : Grid.Window) (ν : Grid.Law)

theorem measurable_priority (j : Label) : Measurable (fun ω => priority ω j) :=
  measurable_subtypeVal.comp ((measurable_pi_apply j.2).comp (preserving_side j.1).measurable.snd)

theorem measurable_height (j : Label) : Measurable (fun ω => N.height ω j) :=
  (Height.measurable_level N.k N.D j.2).comp (preserving_side j.1).measurable.fst.snd

theorem measurable_readChannel (i j : Label) (b : Option Posterior.Axis) (a : Fin 2) :
    Measurable (fun p : Sample × SpinConfiguration 2 => N.readChannel W ν p.1 i j b a p.2) :=
  W.measurable_channel ν _ _ _ measurable_fst (N.measurable_height j)
    ((N.measurable_point j).sub ((measurable_of_countable embed).comp (N.measurable_anchor i))) b a

theorem measurable_table (i : Label) (S : Finset Label) (hi : i ∈ S) :
    Grid.MeasurablePlan (N.depth i.1) (fun ω => N.table W ν ω i S hi) := by
  have hp (j : ↥S) : Measurable fun ω => (N.table W ν ω i S hi).pos j :=
    ((N.measurable_point j).sub (N.measurable_point i)).const_smul (N.length i.1)⁻¹
  refine ⟨hp,?_,fun u => N.measurable_readChannel W ν i u.1 none u.2, ?_⟩
  · intro n l
    simp only [Grid.Included,table,Geometry.interaction_radius, Set.ofPred_and,
      Set.ofPred_forall]
    exact (MeasurableSet.const _).inter ((MeasurableSet.const _).inter
      (MeasurableSet.iInter fun j => MeasurableSet.iInter fun k =>
        measurableSet_le (Geometry.continuous_radius.measurable.comp
          ((hp (l j)).sub (hp (l k)))) measurable_const))
  · intro j b a
    exact (N.measurable_readChannel W ν i j (some b) a).const_smul (N.factor i j b)

theorem measurable_read (p : Part) (i : Label) (S : Finset Label) :
    Measurable (fun z : Sample × SpinConfiguration 2 => N.read W ν p z.1 i S z.2) := by
  by_cases hi : i ∈ S
  · simp only [read,dite_eq_left hi]
    have h : Measurable (fun z : Sample × SpinConfiguration 2 => moveSpin (N.anchor z.1 i) z.2) := by
      have ht : Measurable (fun q : Site × SpinConfiguration 2 => moveSpin q.1 q.2) :=
        measurable_from_prod_countable_right fun u => Measurable.of_eval fun x =>
          measurable_pi_apply (u+x)
      exact ht.comp (((N.measurable_anchor i).comp measurable_fst).prodMk measurable_snd)
    let f (z : Sample × SpinConfiguration 2) := (z.1,moveSpin (N.anchor z.1 i) z.2)
    have hf : Measurable f := measurable_fst.prodMk h
    have he := ((N.measurable_table W ν i S hi).centered ν p).comp hf
    simp only [Function.comp_def,f] at he
    exact he
  · simp only [read,dite_eq_right hi]
    exact measurable_const

end Nets

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root
end
