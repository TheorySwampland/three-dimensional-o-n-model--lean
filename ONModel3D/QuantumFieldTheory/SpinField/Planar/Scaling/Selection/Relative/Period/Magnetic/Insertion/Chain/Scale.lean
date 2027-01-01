module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Chain.Single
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

/-! For a legal rooted family, shrinking the nominal leg multiplies both the marked reading and the root by one character. -/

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
local notation "e" => χ (Subtype.val (F.finer N.soft))
local notation "U" => Network.Flow.Frame.unit

open Tree.Route.Refine (scaled_forest legal_set relabel selected touched nodes_yield rule_scale)
open Tree.Route (rule base_printed)
variable (hL : ∀ x, L (normalize χ x) = L x)
    (hc : ClearAt F O g)
include hf hZ hχ hU hL hc

theorem contact_scale (hm : Margins F N) (c : Fin 2)
    (hw : Proper F (join O (leaf (g,c)))) :
    Z (F.husk N ((O,g,c),0)) = e * Z (join O (leaf (g,c))) ∧
    I (F.husk N ((O,g,c),0)) y = e * I (join O (leaf (g,c))) y := by
  let d := F.finer N.soft
  let R := rule (physical b L (K y) D D₁) (token J) F.ratio y
  have hx : ∀ z r i, normalize χ (token J (z,d*r,i)) =
      χ d.val • normalize χ (token J (z,r,i)) :=
    fun z r i => normalize_mul χ hχ.mul z d r i
  have hs := scaled_forest (legal_set (of_fit hf) hw.legal)
    (relabel (of_fit hf) hw.legal (F.finer_le N.soft) g)
    R (selected F.protect g) (fun i _ => rule_scale b D D₁ hL (hU y) hx y F.ratio g F.protect i)
  rw [touched (of_fit hf) hw.legal,one_touch hf hc,pow_one,← nodes_yield,own_nodes hf hc c hm] at hs
  have hh := hm.husk_proper hf hc c 0
  rw [← base_printed b L (K y) D D₁ y hZ hf hh.legal hh.tuned,
    ← base_printed b L (K y) D D₁ y hZ hf hw.legal hw.tuned,
    field_legal b L D D₁ hf K hh.legal,field_legal b L D D₁ hf K hw.legal]
  exact ⟨hs.base.read hL,hs.root hL (hU y)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Chain
end
