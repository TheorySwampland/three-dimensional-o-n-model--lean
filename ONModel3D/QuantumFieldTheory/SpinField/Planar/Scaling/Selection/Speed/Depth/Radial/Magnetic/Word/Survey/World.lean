module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey.Block
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cross.Place
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Ring.Score

/-! View the translated finite history as an initial letter
configuration. The default used beyond its boundary is never read
by the inner experiment or the terminal annulus. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey

open Reference Meet
open Meet.Erase (inputs rows)
open UniqueCFT.Report (Law)
open Recovery.Layer.Band (Tree)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical

variable {A : Type} [Fintype A] {m : ℕ} {K : Channel (width m) A} (hc : Mixing.Interior K)

open Recovery.Layer.Band.Tree (power extent child child_child group grid outer)
open Recovery.Letter (Word)
open Finset

open Magnetic.Word.Cross (Place Full raw)
open Recovery.Layer.Band.Tree (combine extract extra)
open Meet.Separation (Outside)
variable {D L N R₀ : ℕ}

def world (a : A) (P : Place D L N R₀) (x : Full A A R₀ L N) (i : Site) :=
  if h : i-P.z ∈ box (combine N R₀) then Cross.raw x ⟨i-P.z,h⟩ else a

omit [Fintype A] in
theorem world_view (a : A) (P : Place D L N R₀) (x : Full A A R₀ L N)
    (i : ↥(box (4*D))) : world a P x i.val = P.view x i := by
  rw [world,dite_eq_left (P.covers i.val i.property)]
  rfl

omit [Fintype A] in
theorem world_block (a : A) (P : Place D L N R₀) (x : Full A A R₀ L N) (i : ↥(box N)) :
    (fun j => world a P x (P.z + child R₀ i.val j)) = x.2 i := by
  funext j
  have he : P.z + child R₀ i.val j - P.z = (grid N R₀ (i,j)).val :=
    add_sub_cancel_left ..
  have h : P.z + child R₀ i.val j - P.z ∈ box (combine N R₀) := he.symm ▸ (grid N R₀ (i,j)).property
  rw [world,dite_eq_left h,show (⟨_,h⟩ : ↥(box (combine N R₀))) = grid N R₀ (i,j) from
    Subtype.ext he]
  exact congrFun (congrFun ((group A N R₀).apply_symm_apply x.2) i) j

def position (u : Site) (L : ℕ) : (↥(ring u L) → A) ≃ Outside A (L/2) L :=
  (offset u L).symm.arrowCongr (Equiv.refl A)

theorem world_row (a : A) (t : ℕ) (P : Place D L N (extent m t)) (u : Site)
    (hz : P.z = width (extent m t) • u) (hL : L ≤ N)
    (x : Full A A (extent m t) L N) (o : ↥(ring u L) → A) :
    (rows K (ring u L) t (fun j => world a P x j.val)).mass o =
      (Magnetic.Word.Ring.outside (power (Terminal.rule hc) t)
        (extra (L/2) (extract hL x.2))).mass (position u L o) := by
  rw [ring_mass hc]
  change _ = ∏ i : ↥(outer (L/2) L), (power (Terminal.rule hc) t i.val
    (extra (L/2) (extract hL x.2) i)).mass (o (offset u L i))
  refine prod_congr rfl fun i _ => ?_
  rw [rooted_shift hc,← hz]
  exact congrArg (fun w => (power (Terminal.rule hc) t i.val w).mass (o (offset u L i)))
    (world_block a P x ⟨i.val,Critical.Cut.box_subset hL (mem_sdiff.mp i.property).1⟩)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey
end
