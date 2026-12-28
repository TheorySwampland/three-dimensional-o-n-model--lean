module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Endpoint

/-! Palm restoration in every lattice cell. Both the positions and
the private heights of all other labels are recovered in the coordinates
of the selected root. The other grid can be discarded. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root

open MeasureTheory QFTInfra.Foundation StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin

namespace Nets

variable (N : Nets)

def cellRecord (b : Bool) (x : Site) (p : Sample × Site) :
    Grid.Net.Public (Grid.heights N.k N.D) :=
  publicPlan b (N.record b (N.move x p.1,N.perm x p.1 (b,p.2)))

theorem cellRecord_group (b : Bool) (x : Site) (ω : Sample) (i : Site) :
    (N.cellRecord b x (ω,i)).2.1 = ω.1 :=
  N.record_group b (N.move x ω) _

theorem cellRecord_offset (b : Bool) (x : Site) (ω : Sample) (i : Site) :
    (N.cellRecord b x (ω,i)).1 = N.point ω (b,i) - embed x := by
  rw [← N.point_move x ω (b,i)]
  exact N.record_offset b _ _

theorem cellRecord_center (b : Bool) (x : Site) (ω : Sample) (i : Site)
    (hi : i ∈ N.single ω x b) (j : Site) :
    let z := N.cellRecord b x (ω,i)
    N.point ω (b,i+j) =
      embed x + Grid.Net.center N.k (N.length b) z.1 z.2.1 j := by
  have ha : N.anchor ω (b,i) = x := (N.wide_frame ω.1 b).mem_labels.mp hi
  have he := N.relative_center ω (b,i) j
  rw [ha] at he
  dsimp only
  rw [cellRecord_offset,cellRecord_group,add_comm (embed x)]
  exact sub_eq_iff_eq_add.mp he

theorem cellRecord_height (b : Bool) (x : Site) (ω : Sample) (i j : Site) :
    let z := N.cellRecord b x (ω,i)
    N.height ω (b,i+j) = Height.level N.k N.D z.2.2 j := by
  let a := (N.frame ω.1 b).carry x (side ω b).1.1
  have hp : N.perm x ω (b,i+j) = (b,(a+i)+j) := Prod.ext rfl (add_assoc a i j).symm
  rw [← N.height_move x ω (b,i+j),hp,← N.record_height b (N.move x ω) (a+i) j]
  rfl

theorem measurable_cellRecord (b : Bool) (x : Site) : Measurable (N.cellRecord b x) := by
  have hs := (preserving_side b).measurable
  have hg : Measurable (fun ω : Sample => Grid.turn ω.1⁻¹ (embed x)) :=
    Grid.continuous_turn.measurable.comp (measurable_fst.inv.prodMk measurable_const)
  have hc : Measurable (fun ω : Sample => (N.frame ω.1 b).carry x (side ω b).1.1) :=
    measurable_nearest.comp (hs.fst.fst.sub (hg.const_smul (N.length b / N.k)⁻¹))
  have hp : Measurable (fun p : Sample × Site => N.perm x p.1 (b,p.2)) :=
    measurable_const.prodMk ((hc.comp measurable_fst).add measurable_snd)
  exact (preserving_publicPlan N.k N.D b).measurable.comp
    ((N.measurable_record b).comp
      (((N.preserving_move x).measurable.comp measurable_fst).prodMk hp))

theorem cellPalm (b : Bool) (x : Site) :
    Palm law.toMeasure (fun ω => N.single ω x b)
      ((N.k : ℝ)^3 * (N.length b)⁻¹^3) (Grid.Net.law (Grid.heights N.k N.D))
      (N.cellRecord b x) := by
  have hp := N.palm_publicPlan b
  refine Palm.of_lintegral (N.measurable_single b x) hp.positive (N.measurable_cellRecord b x) ?_
  intro f hf
  have hm := measurable_counted_sum hp.measurable (hf.comp hp.law.measurable)
  rw [← hp.lintegral hf]
  refine Eq.trans ?_ ((N.preserving_move x).lintegral_comp hm)
  refine lintegral_congr fun ω => ?_
  let l := (N.frame ω.1 b).labels x (side ω b).1.1
  have hs : N.single (N.move x ω) 0 b = (N.single ω x b).map l.toEmbedding := by
    ext i
    obtain ⟨j,rfl⟩ := l.surjective i
    refine Iff.trans ?_ (Finset.mem_map' l.toEmbedding (a := j)).symm
    have ha : N.anchor (N.move x ω) (b,l j) = N.anchor ω (b,j) - x :=
      N.anchor_move x ω (b,j)
    change ((l j) ∈ N.single (N.move x ω) 0 b) ↔ j ∈ N.single ω x b
    refine ((N.wide_frame (N.move x ω).1 b).mem_labels).trans ?_
    change N.anchor (N.move x ω) (b,l j) = 0 ↔ _
    rw [ha,sub_eq_zero]
    exact (N.wide_frame ω.1 b).mem_labels.symm
  simp only [N.select_labels,hs,Finset.sum_map]
  rfl

end Nets

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root
end
