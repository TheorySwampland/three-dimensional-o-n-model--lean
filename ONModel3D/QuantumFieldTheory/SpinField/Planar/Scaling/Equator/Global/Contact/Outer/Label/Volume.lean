module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Label.Volume.Close
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Label.Plane
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Plane.Stage

/-! # The fixed low digits of an enlarged high digit state -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Label.Volume

open UniqueCFT.Entropy
local notation "Pattern" => UniqueCFT.Entropy.Pattern

/-- Tracing out added sites and digits retains the low-digit joint in
the same high-digit exterior. -/
theorem discard_digits {A B S T : Finset Sweep.Site} {n k m : ℕ}
    (hk : k ≤ m) (ha : A ⊆ S) (hb : B ⊆ T) (hd : Disjoint S T)
    (hD : S ∪ T ⊆ Equator.Plane.layer n) :
    let μ := Equator.Plane.data (Equator.Plane.sample n)
    let s := Equator.Plane.block k A
    let t := Equator.Plane.block k B
    let S' := Equator.Plane.block m S
    let T' := Equator.Plane.block m T
    let D := Equator.Plane.block m (Equator.Plane.layer n)
    let hs : s ⊆ S' := Equator.Plane.block_mono hk ha
    let ht : t ⊆ T' := Equator.Plane.block_mono hk hb
    let hST : Disjoint S' T' := Equator.Plane.block_disjoint m hd
    ((Channel.discardRecord (Pattern s) (Pattern (S' \ s))).tensor
      (Channel.discardRecord (Pattern t) (Pattern (T' \ t)))).map (Plane.state μ D hs ht hST) =
      Mutual.finiteJoint μ D (hST.mono hs ht) := by
  dsimp only
  apply Plane.discard_state
  rw [← Equator.Plane.block_union]
  exact Equator.Plane.block_mono le_rfl hD

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Label.Volume
end
