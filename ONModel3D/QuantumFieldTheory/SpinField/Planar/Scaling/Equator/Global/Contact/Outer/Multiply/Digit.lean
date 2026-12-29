module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Exterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Insertion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Label.Plane.Swap

/-! Split a finer observation into its original digits and two new
registers. The retained part of its label gains only the new rim. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply

namespace Digit

open Filter MeasureTheory Redraw UniqueCFT.Entropy
open Plane (block Bit)
open Plane.Bridge (Config)
open Entry (head Head observe)
open Recovery.Block.Variation (cell)

theorem left_coordinates {X X' Y I J : Type} [Fintype X] [Fintype X'] [Fintype Y]
    [DecidableEq I] [DecidableEq J] (μ : Measure Config)
    {r : Config → X} {r' : Config → X'} (g : Config → Y)
    {a : X → I} {b : X' → J} (e : X ≃ X') (he : ∀ σ, e (r σ) = r' σ)
    (ht : ∀ x y, b (e x) = b (e y) ↔ a x = a y) :
    Entry.left μ r g a = Entry.left μ r' g b := by
  have hc (x : X) : cell r' (e x) = cell r x := by
    ext σ
    simp only [cell,Set.mem_ofPred_eq,← he σ,e.injective.eq_iff]
  have hm (f : X' → ℝ) (x : X) :
      mass b f (b (e x)) = mass a (fun u => f (e u)) (a x) := by
    rw [mass,mass,fiber,fiber,Finset.sum_filter,Finset.sum_filter,← e.sum_comp]
    exact Finset.sum_congr rfl fun u _ => by simp only [ht]
  simp only [Entry.left,Fintype.sum_prod_type]
  symm
  rw [← e.sum_comp]
  simp only [redrawLeft,hm,hc]

variable {A P : Finset Sweep.Site} {k m : ℕ}

local notation "Pattern" => UniqueCFT.Entropy.Pattern

abbrev high (A : Finset Sweep.Site) (k m : ℕ) := block m A \ block k A
abbrev outer (A P : Finset Sweep.Site) (k m : ℕ) :=
  (block m P \ block m A) \ (block k P \ block k A)
abbrev extra (A P : Finset Sweep.Site) (k m : ℕ) :=
  Pattern (high A k m) × Pattern (outer A P k m)

theorem rim_mono (h : k ≤ m) (A P : Finset Sweep.Site) :
    block k P \ block k A ⊆ block m P \ block m A := by
  rw [← Plane.block_sdiff,← Plane.block_sdiff]
  exact Plane.block_mono h (Finset.Subset.refl _)

def digits (A P : Finset Sweep.Site) (h : k ≤ m) : Head A P m ≃ Head A P k × extra A P k m :=
  ((Mutual.subsetSplit (Plane.block_mono h (Finset.Subset.refl A))).prodCongr
    (Mutual.subsetSplit (rim_mono h A P))).trans (Equiv.prodProdProdComm _ _ _ _)

def tail (A P : Finset Sweep.Site) (k m : ℕ) (σ : Config) : extra A P k m :=
  (observe (high A k m) σ,observe (outer A P k m) σ)

theorem digits_head (A P : Finset Sweep.Site) (h : k ≤ m) (σ : Config) :
    digits A P h (head A P m σ) = (head A P k σ,tail A P k m σ) := rfl

variable {I : Type}

def lift (h : k ≤ m) (a : Head A P k → I) (x : Head A P m) : I :=
  a (digits A P h x).1

theorem lift_head (h : k ≤ m) (a : Head A P k → I) (σ : Config) :
    lift h a (head A P m σ) = a (head A P k σ) := rfl

theorem left_lift [DecidableEq I] {Y : Type} [Fintype Y] (μ : Measure Config) (h : k ≤ m)
    (a : Head A P k → I) (g : Config → Y) :
    Entry.left μ (head A P m) g (Label.tag (lift h a)) =
      Entry.left μ (fun σ => (head A P k σ,tail A P k m σ)) g
        (fun z => (Label.tag a z.1,z.2.2)) := by
  refine left_coordinates μ g (digits A P h) (digits_head A P h) fun x y => ?_
  let e := Mutual.subsetSplit (rim_mono h A P)
  change ((lift h a x,(e x.2).1),(e x.2).2) = ((lift h a y,(e y.2).1),(e y.2).2) ↔
    (lift h a x,x.2) = (lift h a y,y.2)
  simp only [Prod.mk.injEq,and_assoc,← Prod.ext_iff,e.injective.eq_iff]

end Digit

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply
end
