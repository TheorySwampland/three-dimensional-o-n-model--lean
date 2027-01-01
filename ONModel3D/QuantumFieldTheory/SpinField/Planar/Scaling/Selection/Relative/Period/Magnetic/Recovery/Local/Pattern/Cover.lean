module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Pattern.Tuple
import Mathlib.Tactic.Linarith

/-! The full physical integral on the unscaled lattice splits into the uncovered region and disjoint occupied cubes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Pattern

open Network Network.Flow Finset Module
open QFTInfra.Foundation (Point radius)
open Critical (Spacing)
open Mark.Tree (nodes mem_nodes)
open Initial.Place (Valid act)
open scoped Classical Topology

variable {κ : Type} {F : Network.Flow.Frame κ} {w t : Family}

open Filter MeasureTheory
open UniqueCFT.Rigidity.Arc (Jet)
open Selection.Return.Local.Response
open Placement (Layout place stack)
open Flow.Slot (Mass point)
open Word (Data Rule Simple Recognizes)
attribute [local instance] jetGroup jetSpace jetComplete

variable {n k : ℕ} {P : Family → Jet ℂ n} {H : Family → Jet ℂ (n+1)}
    {D : Data n} {q u v s : ℝ} {η : Wide} {a : Spacing}
    {P₀ : Probes n F q} {P₁ : Probes n F u} (p : Full.Chart η P₀ P)
    (p' : Full.Chart η P₁ P) (r : Rule F P H D)
    (hA : 1 ≤ F.protect) (hu : u < 1/2)

open Echo (raised Atom)
open Chamber (site)
open Initial.Place (compose)
open Flow.Slot (scale)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Current.Multiple (norm_le_radius)

variable {A : Type} {I : Finset Site} {i : Site}
    (B₀ : Chamber F u I i) (hqu : q ≤ u)
    (x : Fin I.card → Flow.Slot.Local F q)
    (Y : Fin I.card → Values n (Mass F u))

include hA

theorem near (j : Fin (points (I := I) x).1) :
    ∃ i ∈ I, ‖((points (I := I) x).2 j).center - embed i‖ < q := by
  let z := (points (I := I) x).2 j
  let f := fun l => place (site I l) ⟨1,one_pos⟩ (x l).val
  have hz : z ∈ nodes (stack f) := mem_nodes.mpr ⟨j,rfl⟩
  obtain ⟨l,hl⟩ := (Initial.Place.stack_mem f z).mp hz
  obtain ⟨t,ht⟩ := mem_nodes.mp hl
  refine ⟨_,(I.equivFin.symm l).property,?_⟩
  have hi := Placement.inside_place (x l).property (site I l) ⟨1,one_pos⟩ t
  change ‖((f l).2 t).center - site I l‖ + F.protect * ((f l).2 t).last F.ratio.val < 1*q at hi
  rw [ht,one_mul] at hi
  exact (lt_add_of_pos_right _ (mul_pos (zero_lt_one.trans_le hA)
    (Item.last_pos F.ratio_ge z))).trans hi

theorem away (hv : q < v) : Echo.Away (points (I := I) x) (outside v I) := by
  intro j
  obtain ⟨i,hi,hj⟩ := near hA x j
  refine ⟨v-q,sub_pos.mpr hv,fun y hy => ?_⟩
  apply le_trans _ (norm_le_radius _)
  have hh := norm_sub_le (y-((points (I := I) x).2 j).center) (embed i-((points (I := I) x).2 j).center)
  rw [sub_sub_sub_cancel_right,norm_sub_rev (embed i)] at hh
  linarith only [hh,hj,mem_outside.mp hy i hi]

theorem distinct {y : Point 2} (hy : y ∈ outside v I) (hv : q < v) :
    ∀ j, ((points (I := I) x).2 j).center ≠ y := by
  intro j he
  obtain ⟨i,hi,hj⟩ := near hA x j
  rw [he] at hj
  exact (hj.trans hv).not_ge (mem_outside.mp hy i hi)

omit hA in
theorem cover {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (I : Finset Site) (hv : v ≤ 1/2) {f : Point 2 → E} (hf : Integrable f) :
    (∫ y, f y) = (∫ y in outside v I, f y) +
      ∑ j : Fin I.card, ∫ y in Metric.ball (site I j) v, f y := by
  let S := ⋃ i ∈ I, Metric.ball (embed i) v
  have hm : MeasurableSet S := MeasurableSet.biUnion I.countable_toSet fun _ _ => measurableSet_ball
  have hd (i : Site) (_ : i ∈ I) (j : Site) (_ : j ∈ I) (h : i ≠ j) :
      Disjoint (Metric.ball (embed i) v) (Metric.ball (embed j) v) :=
    Set.disjoint_left.mpr fun _ hi hj =>
      h (((cell_iff.mp (in_cell hv hi)).symm.trans (cell_iff.mp (in_cell hv hj))))
  have hh : (∫ y in S, f y) = ∑ i ∈ I, ∫ y in Metric.ball (embed i) v, f y :=
    integral_biUnion_finset _ (fun _ _ => measurableSet_ball) hd (fun _ _ => hf.integrableOn)
  rw [← integral_add_compl hm hf,hh,add_comm]
  refine congrArg (_ + ·) ?_
  rw [← Finset.sum_attach]
  exact (I.equivFin.symm.sum_comp (fun i => ∫ y in Metric.ball (embed i.val) v, f y)).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Pattern
end
