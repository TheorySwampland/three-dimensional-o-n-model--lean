module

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

/-! The contact domain in the coordinates of its first crossing is the remaining unit shell. -/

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

local notation "C₀" => Joint.Density.Annulus.close

omit [Fintype κ] in
theorem pit_band (O : Family) (g : Sphere) (c : Fin 2) (n : ℕ) :
    C₀ F N (O,g,c) n = band g.1 (F.pit N g * (Q^(n+1))⁻¹) (F.pit N g * (Q^n)⁻¹) := rfl

omit [Fintype κ] in
theorem pit_scale (g : Sphere) (j m : ℕ) :
    (F.sink j g).2.val * (F.pit N U * (Q^m)⁻¹) =
      F.pit N g * (Q^(j+m))⁻¹ := by
  change (bottom F.ratio g j).2.val *
    ((F.finer (N.core+N.hollow)).val*1 * (Q^m)⁻¹) =
    (F.finer (N.core+N.hollow)).val*g.2.val * (Q^(j+m))⁻¹
  rw [bottom_val,pow_add,mul_inv,mul_one]
  ac_rfl

omit [Fintype κ] in
theorem pit_move {O O₀ : Family} {c : Fin 2} (hj : j ≤ n)
    {f : Point 2 → J} {v : J}
    (hu : Total (C₀ F N (O₀,U,c) (n-j)) f v)
    {h : Point 2 → J}
    (he : ∀ z, (F.sink j g).2.val^3 • h (g.1 + (F.sink j g).2.val • z) = f z) :
    Total (C₀ F N (O,g,c) n) h v := by
  rw [pit_band] at hu
  have ht := Weak.translate (F.sink j g).2.property g.1 _ _ hu he
  rw [pit_band]
  rwa [pit_scale,pit_scale,← Nat.add_assoc j (n-j) 1,Nat.add_sub_of_le hj] at ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Chain
end
