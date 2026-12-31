module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Vacuum.Coarse

/-! The second contact relation contains all old exclusions.
Set forbidden products to zero before taking connected components. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Fusion

open Reference Finset
open Translation.Vacuum
open scoped Classical

variable {I J X A : Type} [CommSemiring A]
    {G : Gas I} {H : Gas X} {S : Finset I} {P : I → Finset X}

def compatibleProduct (G : Gas I) (V : I → A) (s : Finset I) :=
  if G.Allowed s then ∏ i ∈ s, V i else 0

theorem empty (G : Gas I) (V : I → A) : compatibleProduct G V ∅ = 1 := by
  simp [compatibleProduct,Gas.Allowed]

theorem union {s t : Finset I} (V : I → A) (h : G.Apart s t) :
    compatibleProduct G V (s ∪ t) = compatibleProduct G V s * compatibleProduct G V t := by
  have hc : G.Allowed (s ∪ t) ↔ G.Allowed s ∧ G.Allowed t :=
    ⟨fun ha => ⟨ha.mono subset_union_left,ha.mono subset_union_right⟩,
      fun ha => ha.1.union ha.2 h⟩
  rw [compatibleProduct,compatibleProduct,compatibleProduct,hc,prod_union h.disjoint]
  by_cases hs : G.Allowed s <;> by_cases ht : G.Allowed t <;> simp [hs,ht]

theorem partition (G : Gas I) (V : I → A) (S : Finset I) :
    G.partition V S = ∑ s ∈ S.powerset, compatibleProduct G V s := by
  rw [Gas.partition,Gas.families,sum_filter]
  rfl

structure Placement (G : Gas I) (H : Gas X) (S : Finset I) (P : I → Finset X) : Prop where
  occupied : ∀ i ∈ S, (P i).Nonempty
  contact : ∀ i ∈ S, ∀ j ∈ S, G.clash i j → ¬ H.Apart (P i) (P j)

theorem Placement.separate (h : Placement G H S P) {s t : Finset I}
    (hs : s ⊆ S) (ht : t ⊆ S) (he : (touch H P).Apart s t) : G.Apart s t :=
  fun i hi j hj hx => he i hi j hj (.inr (h.contact i (hs hi) j (ht hj) hx))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Fusion
end
