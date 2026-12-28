module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Pulse.White

/-! Every subpanel of the chosen labels fits in the same seven-width cube. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Block

open StatisticalMechanics

namespace Band

variable {I : Type} {N : Nets} {r L : ℕ} {ω : Nets.Sample} {b : Bool}
    {c v z : Site} {j : I → Nets.Label} {A : Finset I}

open scoped Classical in
def support (N : Nets) (r : ℕ) (ω : Nets.Sample) (j : I → Nets.Label)
    (A : Finset I) : Finset Site :=
  (box r).filter fun z => (owners N ω j A z).Nonempty

open scoped Classical in
theorem mem_support :
    z ∈ support N r ω j A ↔ z ∈ box r ∧ (owners N ω j A z).Nonempty := Finset.mem_filter

theorem support_subset (p : Panel N r ω b j A c L v) {A' : Finset I} (hs : A' ⊆ A) :
    support N r ω j A' ⊆ move (center c L v) (box (7 * width L)) := by
  intro z hz
  obtain ⟨hz,u,hu⟩ := mem_support.mp hz
  have hz' := (N.mem_footprint.mp (owner_mem hu hz)).2
  obtain ⟨x,hx,hb⟩ := p.incident u (hs (mem_owners.mp hu).1)
  have hu' := (N.mem_footprint.mp hx).2
  rw [ball,mem_move_box,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at hb
  have he := norm_sub_le_norm_sub_add_norm_sub (Grid.embed z) (N.point ω (j u))
    (Grid.embed x)
  rw [norm_sub_rev (N.point ω (j u)) (Grid.embed x),← Grid.embed_sub,Grid.norm_embed] at he
  have hl : (L : ℝ) ≤ width L := by exact_mod_cast (show L ≤ width L by unfold width; omega)
  rw [mem_move_box,Nat.cast_mul,Nat.cast_ofNat]
  exact (norm_sub_le_norm_sub_add_norm_sub z x (center c L v)).trans (by
    linarith only [he,hz',hu',p.fits (j u).1,hb,hl,Nat.cast_nonneg (α := ℝ) (width L)])

end Band

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Block
end
