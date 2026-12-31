module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Vacuum.Branch

/-! The exact marked numerator uses the full scalar partition of the unmarked gas. Its exterior uses the same vacuum corrections. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Vacuum

open Reference Finset Logarithm
open Real (exp)
open Reference.Gas (difference)
open scoped Classical Topology

open Shield.Frontier.Letter (Attached)
open Joining.Precision.Partition (free)

variable {I : Type} {A X : Type*} [CommRing A] [Algebra ℂ A] {G : Gas I} {H : Gas (Atom I)}
    {U : I → Finset X} {N : X → Finset X} {m rank : I → ℕ} {a : I → ℂ} {B : ℝ}
    {S D : Finset I} {R : Finset (Atom I)} {E : Atom I → Finset (Atom I)}

theorem Local.marked (h : Local G S U N m B a) (hr : Set.InjOn rank ↑S)
    (hd : D ⊆ S) (ht : Tracks G H)
    (he : ∀ i ∈ atoms G S, ∀ j ∈ atoms G S, H.clash i j → j ∈ E i)
    (hl : ∀ i ∈ S, i ∉ D → Sum.inl i ∈ R) (V : I → A) :
    G.partition V D = G.partition a S •
      ∑ b ∈ (atoms G S).powerset with Attached E R b,
        part G S (entry G rank a (suppress D V)) b *
          (blocks H).partition (activity G rank S a V)
            (pieces H (free E R (atoms G S) b)) := by
  rw [delete_marked h hr hd]
  refine congrArg (G.partition a S • ·) (branch H _ _ E he
    (part_empty G S (entry G rank a V)) ?_ ?_ ?_)
  · intro u v hh
    refine Eq.trans ?_ (ht.product hh S (entry G rank a V))
    apply congrArg (part G S (entry G rank a V))
    ext
    simp only [mem_union]
  · intro u v hh
    refine Eq.trans ?_ (ht.product hh S (entry G rank a (suppress D V)))
    apply congrArg (part G S (entry G rank a (suppress D V)))
    ext
    simp only [mem_union]
  intro W hw hh
  refine unchanged G rank a V ?_
  intro i hi
  have hx := mem_toLeft.mp hi
  by_contra hn
  exact disjoint_left.mp hh hx (hl i (inl_mem_disjSum.mp (hw hx)) hn)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Vacuum
end
