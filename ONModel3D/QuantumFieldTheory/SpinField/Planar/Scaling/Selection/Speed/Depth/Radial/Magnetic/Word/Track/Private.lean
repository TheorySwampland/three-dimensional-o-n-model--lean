module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Track.True

/-! The outside history may use the whole current base report. Its only direct access to finer letters is beyond the outer collar. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Track

open Critical Reference Finset WordJet
open Stress.Fixed.Construction.Mesh.Root
open Block (width center)
open Recovery.Layer.Band.Tree (combine power extract)
open Recovery.Letter (Word)
open Meet.Reading (project)
open Meet.Separation (transition)
open Magnetic.Word.Cluster (Cell)
open Magnetic.Word.Cross (Place Full Push)
open Magnetic.Word.Random (Kernel)
open Magnetic.Word.Latent (Gate Joint crop add triple stage outcome)
open scoped Classical

variable {A I J : Type} [Fintype A] [Fintype I] [Fintype J] {m h N D : ℕ}
    {K : Channel (width m) A} {S : Finset Site} {a : Cell}
    (hc : Meet.Mixing.Interior K) (hs : K.support (a.rim h) ⊆ S)

variable (hS : S ⊆ box (2*D)) (P : Place D (a.cost h) N m) (hH : a.cost h ≤ N)
local notation "Ω" => Full A A m (a.cost h) N
local notation "R" => Meet.Terminal.rule hc

variable (F : Kernel (↥S → A) I) (G : Kernel ((↥S → A) × (↥(a.rim h) → A)) J)

structure Sides (m : ℕ) (a : Cell) (h : ℕ)
    (F : Kernel (↥S → A) I) (G : Kernel ((↥S → A) × (↥(a.rim h) → A)) J) : Prop where
  inside : ∀ x y, (∀ i : ↥S, Block.index 0 m i.val ∈ a.core → x i = y i) →
    F.mass x = F.mass y
  outside : ∀ x y b, (∀ i : ↥S, Block.index 0 m i.val ∉ a.rim h → x i = y i) →
    G.mass (x,b) = G.mass (y,b)

def near : Kernel (Full A A m (a.cost h) N) I :=
  F.along (crop hS ∘ P.view)

def far : Kernel (Full A A m (a.cost h) N) J :=
  G.along (fun x => (crop hS (P.view x),code A a h x.1))

omit [Fintype A] in
theorem visible (hz : P.z = width m • a.z) (hf : Sides m a h F G)
    {p n : ℕ} (hp : a.r ≤ p) (hn : n ≤ a.cost h) :
    Cross.Inner p (near hS P F).mass ∧ Cross.Outer n (far hS P G).mass := by
  have he : center 0 m a.z = P.z := by simp only [center,zero_add,hz]
  constructor
  · intro x y hxy
    apply hf.inside
    intro i hi
    have ht : i.val ∈ Block.ball 0 m a.z a.r := Block.mem_ball.mpr hi
    rw [Block.ball,Block.mem_move_box,he,← mem_box_norm] at ht
    exact hxy ⟨i.val-P.z,P.covers i.val (Critical.Cut.box_subset
      (by omega : 2*D ≤ 4*D) (hS i.property))⟩ (Critical.Cut.box_subset
       (Nat.add_le_add_right (Nat.mul_le_mul_right _ hp) _) ht)
  intro x y hb hxy
  change G.mass (_,code A a h x.1) = G.mass (_,code A a h y.1)
  rw [hb]
  refine hf.outside _ _ _ fun i hi => hxy
    ⟨i.val-P.z,P.covers i.val (Critical.Cut.box_subset (by omega : 2*D ≤ 4*D) (hS i.property))⟩ ?_
  intro hh
  apply hi
  apply Block.mem_ball.mp
  rw [Block.ball,Block.mem_move_box,he,← mem_box_norm]
  exact Critical.Cut.box_subset (Nat.add_le_add_right (Nat.mul_le_mul_right _ hn) _) hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Track
end
