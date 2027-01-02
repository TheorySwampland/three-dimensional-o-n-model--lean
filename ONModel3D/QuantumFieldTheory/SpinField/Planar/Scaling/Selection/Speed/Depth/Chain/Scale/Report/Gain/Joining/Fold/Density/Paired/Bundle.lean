module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Entry.Estimate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Local.Control
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Layout.Sensor

/-! The inner and outer reports can have different depths. Charge both at the larger depth, without changing any sample. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Paired

open Finset Reference TreeJet WordJet
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical

variable {A I J : Type} [Fintype A] [Fintype I] [Fintype J]
    {m n t b b' N B k : ℕ} {K : Channel (width m) A}
    {S : Finset Site} {D E : Set Site}
    {P : Kernel (↥S → A) I} {T : Kernel (↥S → A) J}
    {Q : Model (↥S → A)} {r δ η : ℝ}

attribute [local instance] Entry.Bundle.finite

def promote (h : Entry.Bundle K n b D P) (hn : n ≤ t) (hb : b ≤ b') :
    Entry.Bundle K t b' D P where
  ι := h.ι
  item := h.item
  depth i := (h.depth i).trans hn
  card := h.card.trans hb
  within := h.within
  localize := h.localize
  separate := h.separate
  index := h.index
  product := h.product

theorem cost_mono (hn : 1 ≤ n) (ht : n ≤ t) (hN : 1 ≤ N) :
    Entry.cost 1 n ≤ Entry.cost N t := by
  unfold Entry.cost
  exact (Nat.pow_le_pow_left ht _).trans (Nat.pow_le_pow_right (hn.trans ht) (by omega))

theorem join [Nonempty A] (hB : TreeJet.Layout.budget m N ≤ B)
    (ht : 25*width m ≤ t) (hs : StableLaw K B t k r δ η Q)
    (hp : Entry.Bundle K t (t*Entry.cost N t) D P)
    (hq : Entry.Bundle K t (t*Entry.cost N t) E T) (hd : Disjoint D E) :
    Q.Faithful (P.join T) k r δ η :=
  hs (Nat.le_mul_of_pos_left _ (by unfold TreeJet.Layout.budget at hB; omega))
    (Entry.joined_sensed hB ht hp hq hd)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Paired
end
