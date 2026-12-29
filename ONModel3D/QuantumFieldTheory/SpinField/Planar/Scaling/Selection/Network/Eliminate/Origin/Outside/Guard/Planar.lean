module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Outside.Guard.Control
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Wave.Region

/-! Reindex the bits of a planar subset of the lattice by its plane sites. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Outside.Guard

open UniqueCFT.Entropy (readPattern)
open Equator.Plane (Bit block place mem_block)
open Equator.Plane.Bridge (place_inj)
open Equator.Prior (flat)
open Equator.Prior.Volume (mem_flat)

theorem bits_mono (k : ℕ) {A B : Finset Site} (h : A ⊆ B) : bits k A ⊆ bits k B :=
  fun _ hi => mem_bits.mpr ⟨h (mem_bits.mp hi).1,(mem_bits.mp hi).2⟩

theorem bits_disjoint (k : ℕ) {A B : Finset Site} (h : Disjoint A B) : Disjoint (bits k A) (bits k B) :=
  Finset.disjoint_left.mpr fun _ ha hb => Finset.disjoint_left.mp h (mem_bits.mp ha).1 (mem_bits.mp hb).1

theorem place_bit_mem (k : ℕ) (A : Finset UniqueCFT.Entropy.Sweep.Site) (i : Bit) :
    (place i.1,i.2) ∈ bits k (flat A) ↔ i ∈ block k A := by
  rw [mem_bits, mem_flat, mem_block]

def planarIndex (k : ℕ) (A : Finset UniqueCFT.Entropy.Sweep.Site) : ↥(block k A) ≃ ↥(bits k (flat A)) :=
  Equiv.ofBijective (fun i => ⟨(place i.val.1,i.val.2), (place_bit_mem k A i.val).mpr i.property⟩) <| by
    constructor
    · intro i j h
      have he := congrArg Subtype.val h
      exact Subtype.ext (Prod.ext (place_inj (congrArg Prod.fst he)) (congrArg (fun p : Site × ℕ => p.2) he))
    · rintro ⟨⟨x,j⟩,hx⟩
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp (mem_bits.mp hx).1
      exact ⟨⟨(a,j),mem_block.mpr ⟨ha,(mem_bits.mp hx).2⟩⟩,rfl⟩

def planar (k : ℕ) (A : Finset UniqueCFT.Entropy.Sweep.Site) : UniqueCFT.Entropy.Pattern (bits k (flat A)) ≃ UniqueCFT.Entropy.Pattern (block k A) :=
  (planarIndex k A).symm.arrowCongr (Equiv.refl Bool)

theorem planar_apply (k : ℕ) (A : Finset UniqueCFT.Entropy.Sweep.Site) (p : UniqueCFT.Entropy.Pattern (bits k (flat A))) (i : ↥(block k A)) :
    planar k A p i = p (planarIndex k A i) := rfl

theorem planar_read (k : ℕ) (A : Finset UniqueCFT.Entropy.Sweep.Site) (σ : SpinConfiguration 2) :
    planar k A (readPattern (bits k (flat A)) (word σ)) =
      readPattern (block k A) (Equator.Plane.word σ) := rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Outside.Guard
end
