module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Chain.Pit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Initial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Chain.Field
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Point
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Chain.Refine
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Chain.Husk
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Annulus.ScaleBack
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Tree.Route.Affine.Focus
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Affine
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Recurrence
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Tree.Route.Base
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Tree.Route.Plain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Socket
import Mathlib.Tactic.Abel

/-! The nominal unit at a contact point need not fit its outer template. The centers are nevertheless all distinct. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Chain

open Network Network.Flow
open Network.Flow.Mark (Book Space word token)
open Network.Flow.Mark.Book (sphere)
open QFTInfra.Foundation (Point radius)
open Insertion.Tree (Branch Template)
open Insertion.Tree.Route (packet hit)
open Finset
open scoped Classical
variable {κ J : Type} [Fintype κ] [CommRing J] [Algebra ℝ J]
    (F : Network.Flow.Frame κ) (b : Book κ) (L H : Space J →ₗ[J] J) (D : Module.End J (κ → J))
    (t : Sphere → Template (Space J) J κ)
    (y : Point 2) (g : Sphere)
local notation "E" => Space J
local notation "R₀" => Branch (Space J) Sphere

open Insertion.Tree.Route (sample physical)
open Insertion.Tree (evaluates forest)
open Network.Flow.Mark.Tree (nodes nodes_join)
open Network.Flow.Room
variable (D₁ : Matrix κ κ J) {w O v : Family} {F g} (hf : Fit F)

open Joint.Density
open Joint.Density.Annulus (total Total remote outer output far wrapped crown)
open Insertion.Tree.Route.Affine (Covariant)
open scoped Matrix
variable (K : Point 2 → Space J →ₗ[J] J)
    {N : Tuning κ} {n j : ℕ}
    {Z : Family → J} (hZ : b.Printed L D F Z) (he : F.ends = b.ends)
    (p₀ : Slot.Placement F (1/3)) (hK : Covariant K)
local notation "A" => Matrix.of (Book.entry D)
local notation "Q" => (F.ratio.val)

open Letter.Period.Magnetic.Print (Character)
open Network.Flow.Mark (word_leaf moment word_join)
open Joint.Density.Annulus (near masked input stem)
variable {χ : ℝ → J} (hχ : Character χ) (hU : ∀ y x, K y (normalize χ x) = K y x)
local notation "I" => field b L D D₁ K F
local notation "B" => χ F.ratio.val
local notation "U" => Network.Flow.Frame.unit

open Letter.Period.Magnetic.Short (locations)
local notation "T₀" => Joint.Density.Annulus.plain

omit [Fintype κ] in
include hf in
theorem clear_gap (hc : ClearAt F O g) (hp : Plain O) (i : Fin O.1) :
    g.2.val < radius (locations O i - g.1) := by
  have hz := (hc.clear i).resolve_right (by
    have h : (O.2 i).hole F.protect = 0 := by
      have ht := hp i
      cases hr : O.2 i with
      | inl x => rfl
      | inr x => rw [hr] at ht; exact (Nat.succ_ne_zero _ ht).elim
    rw [h]
    exact (add_pos_of_nonneg_of_pos (Mobius.radius_nonneg _) g.2.property).not_gt)
  exact (lt_add_of_pos_right _ (mul_pos hf.pos ((O.2 i).last_pos F.ratio_ge))).trans hz

omit [Fintype κ] in
include hf in
theorem rooted_positions (hc : ClearAt F O g) (hp : Plain O) (c : Fin 2) :
    Mark.Interior (T₀ (O,g,c)) ∧
      ∃ i, locations (T₀ (O,g,c)) i = g.1 ∧
        ∀ j, i ≠ j → g.2.val < radius (locations (T₀ (O,g,c)) j - g.1) := by
  let X : Fin (O.1+1) → Point 2 := locations (T₀ (O,g,c))
  have hl (i : Fin O.1) : X (Fin.castAdd 1 i) = locations O i := by
    simp only [X,locations,Joint.Density.Annulus.plain,join,leaf,Fin.append_left]
  have hr (i : Fin 1) : X (Fin.natAdd O.1 i) = g.1 := by
    simp only [X,locations,Joint.Density.Annulus.plain,join,leaf,Fin.append_right]
    rfl
  have hd (i : Fin O.1) : locations O i ≠ g.1 := by
    intro h
    have he := clear_gap hf hc hp i
    rw [h,sub_self,Mobius.Table.radius_zero] at he
    exact g.2.property.not_gt he
  have hinj : Function.Injective X := by
    have hi : Function.Injective (locations O) := (Mark.plain_interior hf hc.legal hp).2
    intro i j hij
    cases i using Fin.addCases <;> cases j using Fin.addCases
    · rw [hl,hl] at hij
      exact congrArg (Fin.castAdd 1) (hi hij)
    · rw [hl,hr] at hij
      exact (hd _ hij).elim
    · rw [hr,hl] at hij
      exact (hd _ hij.symm).elim
    exact congrArg (Fin.natAdd O.1) (Subsingleton.elim _ _)
  refine ⟨⟨hp.join (fun _ => rfl),hinj⟩,Fin.natAdd O.1 (0 : Fin 1),hr _,?_⟩
  change ∀ j : Fin (O.1+1), Fin.natAdd O.1 (0 : Fin 1) ≠ j → g.2.val < radius (X j - g.1)
  intro j hj
  cases j using Fin.addCases with
  | left j => rw [hl]; exact clear_gap hf hc hp j
  | right j => exact (hj (congrArg (Fin.natAdd O.1) (Subsingleton.elim _ _))).elim

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Chain
end
