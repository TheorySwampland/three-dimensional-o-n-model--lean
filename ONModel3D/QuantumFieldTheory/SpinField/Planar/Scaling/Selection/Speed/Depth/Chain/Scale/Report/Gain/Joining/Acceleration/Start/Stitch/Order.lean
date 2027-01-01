module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Magnetic.Match
import Mathlib.Tactic.Linarith

/-! Reducing the protection factor enlarges the legal domain and preserves the entire branching order wherever the original program was legal. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Stitch

open Finset Network Network.Flow Network.Flow.Mark
open Spherical Spherical.Mixed
open Spherical.Mixed.Magnetic (Carries Compatible allowed)
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open scoped Classical

variable {κ J : Type} [CommRing J] {z : Atlas.Space}

open Speed.Depth.Radial.Magnetic.Word
open Diagram.Forest (children roots IsParent)
variable {F G : Frame κ} {O : Family} {A D B : ℝ} {i j : Item}

theorem hole_antitone (ha : 1 ≤ A) (hd : A ≤ D) (j : Item) : j.hole D ≤ j.hole A := by
  cases j with
  | inl _ => exact le_rfl
  | inr j =>
    exact div_le_div_of_nonneg_left j.2.1.property.le (one_pos.trans_le ha) hd

theorem within (ha : 1 ≤ A) (hd : A ≤ D) (hb : 1 ≤ B)
    (h : Within D B i j) : Within A B i j :=
  (add_le_add le_rfl (mul_le_mul_of_nonneg_right hd (i.last_pos hb).le)).trans_lt
    (h.trans_le (hole_antitone ha hd j))

theorem apart (hd : A ≤ D) (hb : 1 ≤ B) (h : Apart D B i j) : Apart A B i j :=
  (add_le_add (mul_le_mul_of_nonneg_right hd (i.last_pos hb).le)
    (mul_le_mul_of_nonneg_right hd (j.last_pos hb).le)).trans_lt h

theorem relax (ha : 1 ≤ A) (hd : A ≤ D) (hb : 1 ≤ B)
    (h : Legal D B O.2) : Legal A B O.2 := by
  intro i j hij
  exact Or.imp (apart hd hb) (Or.imp (within ha hd hb) (within ha hd hb)) (h hij)

theorem same_within (ha : 1 ≤ A) (hd : A ≤ D) (hb : 1 ≤ B)
    (h : Legal D B O.2) (i j : Fin O.1) : Within D B (O.2 i) (O.2 j) ↔ Within A B (O.2 i) (O.2 j) := by
  refine ⟨within ha hd hb,fun h₀ => ?_⟩
  have hs := Tree.smaller ha hb h₀
  have hn : i ≠ j := by rintro rfl; exact lt_irrefl _ hs
  rcases h hn with hr|hr|hr
  · have hp := apart hd hb hr
    have ht := Tree.hole_bound ha hb (O.2 j)
    have hu := mul_pos (one_pos.trans_le ha) ((O.2 i).last_pos hb)
    unfold Apart at hp
    unfold Within at h₀
    linarith only [hu,ht,hp,h₀]
  · exact hr
  exact (not_lt.mpr hs.le (Tree.smaller ha hb (within ha hd hb hr))).elim

theorem same_children (ha : 1 ≤ A) (hd : A ≤ D) (hb : 1 ≤ B) (h : Legal D B O.2)
    (p : Option (Diagram.Branch (form (kinds O)))) :
    children D B (Tree.data O) univ p = children A B (Tree.data O) univ p := by
  have he (i j) : Diagram.BranchInside D B (Tree.data O) i j ↔
      Diagram.BranchInside A B (Tree.data O) i j := by
    rw [← Tree.item_within,← Tree.item_within,Tree.item_draw,Tree.item_draw]
    exact same_within ha hd hb h _ _
  ext i
  cases p <;> simp only [Diagram.Forest.mem_children,IsParent,he]

theorem same_program {α β : Type} [Fintype κ]
    (d : Cut.Scheme (form (kinds O)) α β κ) (ha : 1 ≤ A) (hd : A ≤ D) (hb : 1 ≤ B)
    (h : Legal D B O.2) :
    d.program D B (Tree.data O) = d.program A B (Tree.data O) := by
  have hs (n) : d.build D B (Tree.data O) n = d.build A B (Tree.data O) n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      funext i
      cases i with
      | inl _ => rfl
      | inr i => simp only [Cut.Scheme.build,Cut.Scheme.step,same_children ha hd hb h,ih]
  rw [Cut.Scheme.program,Cut.Scheme.program,roots,roots,same_children ha hd hb h,
    Cut.Scheme.branch,Cut.Scheme.branch,hs]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Stitch
end
