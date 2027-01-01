module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Enclose
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Husk
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Book.Order

/-! Reading the contact stem at a reference sample gives the very same bridge entry. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density

open Mark
open Mark.Book (sphere)
open Room
open scoped Classical Matrix

namespace Wall

variable {κ J : Type} [Fintype κ] [CommRing J] [Algebra ℝ J]
    {b : Book κ} {L : Space J →ₗ[J] J} {D : Module.End J (κ → J)}
    {F : Frame κ} {N : Tuning κ} {Z : Family → J}
    {w v O : Family} {g : Sphere} (hf : Fit F) (h : b.Printed L D F Z)

open Letter.Period.Magnetic

theorem placed (w : Family) : Placement.place Frame.unit.1 Frame.unit.2 w = w := by
  have hs (i : Item) : Placement.shift 0 i = i := by
    cases i <;> simp [Placement.shift]
  rcases w with ⟨n,w⟩
  refine congrArg (Sigma.mk n) (funext fun i => ?_)
  change Placement.shift 0 (Item.scale ⟨1,one_pos⟩ (w i)) = _
  rw [scale_one,hs]

omit [Fintype κ] in
theorem stem_sample (hm : Margins F N) (c : Fin 2) (i j : Fin F.ends.count) (n : ℕ) :
    F.stem N j (F.sample N i c,n) =
      join (F.topWord i Frame.unit.2) (Mark.enter F (n+1) (F.lowWord j)) := by
  simp only [Frame.stem,Frame.sample,hm.core_eq]
  rw [← place_arm,placed]
  rfl

include hf h in
theorem stress {r : J} (hd : Dilates (moment L) F.ratio r)
    (ha : Ample F N F.bound) (p : Slot.Placement F (1/3))
    (c : Fin 2) (i j : Fin F.ends.count) (n : ℕ) :
    Z (F.stem N j (F.sample N i c,n)) = Z (F.bridge i j (n+1)) := by
  have hl := Book.legal_bridge hf i j (n+1)
  have hw : Proper F (F.stem N j (F.sample N i c,n)) :=
    ha.stem_proper hf p (ha.margins.sample hf p i c) c j n
  rw [b.state_eq L D h hw.legal hw.tuned,b.state_eq L D h hl (Book.tuned_bridge p i j (n+1))]
  symm
  apply b.common D hf hd hl hw.legal (n+1)
  rw [stem_sample ha.margins]
  exact Book.nodes_bridge F i j _

end Wall

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density
end
