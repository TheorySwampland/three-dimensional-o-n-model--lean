module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.History.Private
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Local.Control
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Production.Transfer

/-! A larger spatial box uses an unchanged observation depth. Widen the polynomial record and exponential extent budgets together. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Endcap.Domain

open Critical Filter Finset Real Reference WordJet TreeJet
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical Topology

variable {A X : Type} [Fintype A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m B C j k N : ℕ} {K : Channel (width m) A} {S : Finset Site}
    {l : Filter ℕ} {T : ℕ → ℕ} {U : ℤ → Expansion ℕ A X}
    {r δ η α : ℝ} {Q : Model (↥S → A)}

def budget (B C : ℕ) := B*C + B*2

theorem bound (B C j : ℕ) : B*(C*j) ≤ budget B C*j := by
  rw [← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (Nat.le_add_right ..)

theorem count (hj : C ≤ j) (hj' : 1 ≤ j) (B : ℕ) :
    (C*j)^B ≤ j^(budget B C) := by
  refine (Nat.pow_le_pow_left (Nat.mul_le_mul_right j hj) B).trans ?_
  rw [← sq,← pow_mul,Nat.mul_comm 2]
  exact Nat.pow_le_pow_right hj' (Nat.le_add_left ..)

theorem extent (B C j : ℕ) :
    exp (B*((C*j:ℕ):ℝ)) ≤ exp (budget B C*(j:ℝ)) := by
  exact exp_le_exp.mpr (by exact_mod_cast bound B C j)

theorem window (B C j : ℕ) :
    box ⌈exp (B*((C*j:ℕ):ℝ))⌉₊ ⊆ box ⌈exp (budget B C*(j:ℝ))⌉₊ :=
  Critical.Cut.box_subset (Nat.ceil_mono (extent ..))

theorem transfer (hc : 1 ≤ C) (hj : C ≤ j)
    (ht : Transferable K (budget B C) j k r δ η Q) :
    Transferable K B (C*j) k r δ η Q := by
  intro I J _ _ t H u a P V ho
  obtain ⟨n,hn,hp⟩ := ho.annulus
  obtain ⟨n',hn',hp'⟩ := ho.inner
  have hm := count hj (hc.trans hj) B
  exact ht ⟨ho.window.trans (window ..),
    (Nat.pow_le_pow_left (Nat.le_mul_of_pos_left j hc) _).trans ho.height,
    ho.depth.trans (bound ..),ho.size.trans (extent ..),ho.position.trans (extent ..),
    ho.sides,⟨n,hn.trans (bound ..),hp.widen hm⟩,⟨n',hn'.trans (bound ..),hp'.widen hm⟩⟩

theorem stability (hc : 1 ≤ C) (hj : C ≤ j)
    (hs : StableLaw K (budget B C) j k r δ η Q) :
    StableLaw K B (C*j) k r δ η Q := by
  intro I _ P n hn hp
  exact hs (hn.trans (bound ..)) (hp.widen (count hj (hc.trans hj) B))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Endcap.Domain
end
