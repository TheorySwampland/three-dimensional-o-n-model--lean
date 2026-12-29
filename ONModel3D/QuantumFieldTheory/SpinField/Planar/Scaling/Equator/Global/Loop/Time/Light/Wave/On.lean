module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Wave.Side
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Wave.Support

/-! Passing support and disjointness to moving patches. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Wave

open Filter

variable {U : Ultrafilter Index} {A B : Patch} {X Y : Ultra.operators Layer}

theorem On.mono (h : On U A X) (h₁ : ∀ᶠ p : Index in U, A.bits p ⊆ B.bits p)
    (h₂ : ∀ᶠ p : Index in U, B.bits p ⊆ Patch.total p) : On U B X := by
  filter_upwards [h, h₁, h₂] with p ha hab hb
  obtain ⟨_,x,hx⟩ := ha
  obtain ⟨y,hy⟩ := enlarge hab hb x
  exact ⟨hb,y,hx.trans hy⟩

theorem On.commute (h : On U A X) (k : On U B Y)
    (hd : ∀ᶠ p : Index in U, Disjoint (A.bits p) (B.bits p)) :
    ∀ᶠ p : Index in U, Commute (X.val p) (Y.val p) := by
  filter_upwards [h, k, hd] with p ha hb hdis
  obtain ⟨hs,x,hx⟩ := ha
  obtain ⟨ht,y,hy⟩ := hb
  rw [hx,hy]
  exact disjoint_commute hdis hs ht x y

theorem On.remove (h : On U (A.remove B) X)
    (hb : ∀ᶠ p : Index in U, B.bits p ⊆ Patch.total p) : On U B X :=
  h.mono (.of_forall fun _ => Plane.block_mono le_rfl Finset.sdiff_subset) hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Wave
end
