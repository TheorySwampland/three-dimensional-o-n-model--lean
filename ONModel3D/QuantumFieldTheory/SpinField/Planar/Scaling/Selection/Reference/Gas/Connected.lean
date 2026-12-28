module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Gas.Pressure

/-! Only nonempty connected scalar clusters meeting at least one kept
object enter a correction. They are selected independently, with no
exclusion constraint between the scalar clusters themselves. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Gas

open Finset Real
open scoped Classical

variable {I : Type*} (G : Gas I)

def Connected (s : Finset I) : Prop :=
  s.Nonempty ∧ ∀ u v : Finset I, u.Nonempty → v.Nonempty → s = u ∪ v → ¬G.Apart u v

def marked (s b : Finset I) := (G.removedSets s b).filter G.Connected

theorem mem_marked {s b t : Finset I} :
    t ∈ G.marked s b ↔
      t ⊆ s ∧ G.Connected t ∧ ∃ i ∈ t, ∃ j ∈ b, G.clash i j := by
  rw [marked, mem_filter, G.affects]
  tauto

variable {G} {a w : I → ℝ} {s t : Finset I}

theorem Small.connected (h : G.Small a w s) {b : Finset I}
    (ht : t ∈ G.removedSets s b) (he : 1 + G.adjustment a t ≠ 1) : G.Connected t := by
  obtain ⟨hs,i,hi,_⟩ := G.affects.mp ht
  refine ⟨⟨i,hi⟩, fun u v hu hv hd ha => ?_⟩
  subst t
  have hc := (h.restrict hs).split hu hv ha
  exact he (by rw [adjustment,hc,neg_zero,exp_zero,sub_self,add_zero])

theorem Small.scalar (h : G.Small a w s) (b : Finset I) :
    G.partition a (G.avoid s b) = exp (G.pressure a s) *
      ∑ t ∈ (G.marked s b).powerset, ∏ f ∈ t, G.adjustment a f := by
  have he : (∏ t ∈ G.marked s b, (1 + G.adjustment a t)) =
      ∏ t ∈ G.removedSets s b, (1 + G.adjustment a t) :=
    prod_filter_of_ne fun _ ht => h.connected ht
  rw [h.deleted,← he,prod_one_add,pressure,exp_log h.positive]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Gas
