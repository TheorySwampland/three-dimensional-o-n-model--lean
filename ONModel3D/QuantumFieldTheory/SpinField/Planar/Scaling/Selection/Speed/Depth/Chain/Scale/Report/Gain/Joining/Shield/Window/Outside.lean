module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Window.Separate

/-! After projection every price left in the numerator still has all
its ancestors outside the stopped forest. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter

open Finset
open scoped Classical

namespace Physical.Window

variable {m n j k : ℕ} {L R : Experiment.Layout m} {Λ Z : Finset Site}
    {T : Type} {I : Finset T}
    (h : Experiment.Extends (region L Λ) R n)

theorem select_iff {L' : Experiment.Layout m} (e : Experiment.Extends L' R n)
    (S : Finset R.Index) (z : ↥L'.nodes) : z ∈ select e S ↔ place e z ∈ S :=
  ⟨fun hz => (mem_filter.mp hz).2,fun hz => mem_filter.mpr ⟨mem_univ _,hz⟩⟩

section

attribute [local instance 2000] indexDecidable stopDecidable

theorem send_member {S : Finset R.Index} {x : L.Index} (hx : x ∈ chosen h S) :
    send h x ∈ S := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  exact (select_iff h S i).mp hi

theorem send_level {x : L.Index} {S : Finset R.Index} (hx : x ∈ chosen h S) :
    R.level (send h x) = n+1+L.level x := by
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  exact Nat.add_assoc _ _ _

theorem chosen_le (S : Finset R.Index) : (chosen h S).card ≤ S.card := by
  refine card_image_le.trans ?_
  rw [← card_image_of_injective _ (place_injective h)]
  exact card_le_card (image_subset_iff.mpr fun z hi => (select_iff h S z).mp hi)

end

theorem outside (he : n+1+j = k) (F : Slice R I)
    (hz : ∀ z ∈ Z, (j+1,z) ∈ L.nodes) (hz' : ∀ z ∈ Z, (k+1,z) ∈ R.nodes)
    {z : ↥Z} (hv : z ∉ F.removed (shadows hz'))
    {x : L.Index} (hx : x ∈ chosen h F.bottom) :
    Disjoint ((shadows hz).sites z) (below L x) := by
  have hr : send h (root hz z) = root hz' z :=
    congrArg Sum.inr (Subtype.ext (Prod.ext (by change n+1+(j+1) = k+1; omega) rfl))
  refine disjoint_left.mpr ?_
  intro y hy hy'
  have hy₁ := send_below h (x := root hz z) hy
  rw [hr] at hy₁
  have hy₂ := below_subset F.prior (F.included (send_member h hx)) (send_below h hy')
  exact disjoint_left.mp (F.disjoint_prices (shadows hz')) hy₂
    (mem_biUnion.mpr ⟨z,mem_compl.mpr hv,hy₁⟩)

end Physical.Window

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
