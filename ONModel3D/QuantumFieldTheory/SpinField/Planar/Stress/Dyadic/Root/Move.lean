module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Nets
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Priority

/-! Stationarity of the superimposed grids. Each has its own phase,
but the same physical translation must act on both. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root

open MeasureTheory QFTInfra.Foundation StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin

namespace Nets

def relabel (f : Bool → Site ≃ Site) : Label ≃ Label where
  toFun i := (i.1, f i.1 i.2)
  invFun i := (i.1, (f i.1).symm i.2)
  left_inv i := Prod.ext rfl ((f i.1).symm_apply_apply _)
  right_inv i := Prod.ext rfl ((f i.1).apply_symm_apply _)

theorem preserving_side (b : Bool) :
    MeasurePreserving (fun ω => side ω b) law.toMeasure Height.orderedLaw.toMeasure := by
  cases b
  · exact measurePreserving_fst.comp measurePreserving_snd
  · exact measurePreserving_snd.comp measurePreserving_snd

theorem distinct :
    ∀ᵐ ω ∂law.toMeasure, ∀ i j : Label, i.1 = j.1 → priority ω i = priority ω j → i = j := by
  have ha (b : Bool) : ∀ᵐ ω ∂law.toMeasure, Function.Injective (side ω b).2 :=
    (preserving_side b).quasiMeasurePreserving.ae Height.ordered_ae_injective
  filter_upwards [ae_all_iff.mpr ha] with ω hω
  rintro ⟨b,i⟩ ⟨c,j⟩ h₀ he
  change b = c at h₀
  subst c
  exact Prod.ext rfl (hω b (Subtype.ext he))

variable (N : Nets)

def move (u : Site) (ω : Sample) : Sample :=
  (ω.1, Height.ordered N.k N.D (N.frame ω.1 false) u ω.2.1,
    Height.ordered N.k N.D (N.frame ω.1 true) u ω.2.2)

def perm (u : Site) (ω : Sample) : Label ≃ Label :=
  relabel fun b => (N.frame ω.1 b).labels u (side ω b).1.1

theorem side_move (u : Site) (ω : Sample) (b : Bool) :
    side (N.move u ω) b = Height.ordered N.k N.D (N.frame ω.1 b) u (side ω b) := by
  cases b <;> rfl

theorem point_move (u : Site) (ω : Sample) (i : Label) :
    N.point (N.move u ω) (N.perm u ω i) = N.point ω i - embed u := by
  change (N.frame ω.1 i.1).position (side (N.move u ω) i.1).1.1 (N.perm u ω i).2 = _
  rw [side_move]
  exact Frame.position_move _ _ _ _

theorem anchor_move (u : Site) (ω : Sample) (i : Label) :
    N.anchor (N.move u ω) (N.perm u ω i) = N.anchor ω i - u := by
  rw [anchor, point_move, sub_eq_add_neg, ← map_neg, nearest_add]
  rfl

theorem height_move (u : Site) (ω : Sample) (i : Label) :
    N.height (N.move u ω) (N.perm u ω i) = N.height ω i := by
  change Height.level N.k N.D (side (N.move u ω) i.1).1.2 (N.perm u ω i).2 = _
  rw [side_move]
  exact Height.labels_level _ _ _ _ _ _

theorem priority_move (u : Site) (ω : Sample) (i : Label) :
    priority (N.move u ω) (N.perm u ω i) = priority ω i := by
  change ((side (N.move u ω) i.1).2 (N.perm u ω i).2).val = _
  rw [side_move]
  exact congrArg Subtype.val (Height.ordered_value N.k N.D (N.frame ω.1 i.1) u (side ω i.1) i.2)

theorem measurable_ordered (u : Site) (b : Bool) :
    Measurable (fun p : SpinGroup 3 × Height.Ordered =>
      Height.ordered N.k N.D (N.frame p.1 b) u p.2) := by
  let d (p : SpinGroup 3 × Height.Ordered) := p.2.1.1 - (N.frame p.1 b).symm (embed u)
  have hd : Measurable d := by
    have hg : Measurable (fun p : SpinGroup 3 × Height.Ordered => Grid.turn p.1⁻¹ (embed u)) :=
      Grid.continuous_turn.measurable.comp (measurable_fst.inv.prodMk measurable_const)
    exact measurable_snd.fst.fst.sub (hg.const_smul (N.length b / N.k)⁻¹)
  have hc := measurable_nearest.comp hd
  refine ((measurable_phase.comp hd).prodMk
    ((Height.measurable_shift N.k N.D).comp (hc.neg.prodMk measurable_snd.fst.snd))).prodMk ?_
  exact Measurable.of_eval fun i =>
    Height.measurable_select.comp ((hc.neg.add measurable_const).prodMk measurable_snd.snd)

theorem preserving_move (u : Site) : MeasurePreserving (N.move u) law.toMeasure law.toMeasure := by
  let m := Height.orderedLaw.toMeasure
  let f (g : SpinGroup 3) (b : Bool) := Height.ordered N.k N.D (N.frame g b) u
  change MeasurePreserving (N.move u) ((uniformGroup 3).toMeasure.prod (m.prod m))
    ((uniformGroup 3).toMeasure.prod (m.prod m))
  refine (MeasurePreserving.id (uniformGroup 3).toMeasure).skew_product
    (g := fun g (p : Height.Ordered × Height.Ordered) => (f g false p.1, f g true p.2)) ?_ ?_
  · exact ((N.measurable_ordered u false).comp
      (measurable_fst.prodMk measurable_snd.fst)).prodMk
      ((N.measurable_ordered u true).comp (measurable_fst.prodMk measurable_snd.snd))
  · exact .of_forall fun g => ((Height.preserving_ordered N.k N.D (N.frame g false) u).prod
      (Height.preserving_ordered N.k N.D (N.frame g true) u)).map_eq

end Nets

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root
end
