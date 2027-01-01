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

/-! Normalize the innermost pin before moving the outer word to the coordinates of a crossing. -/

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

include hU in
omit [Fintype κ] [Algebra ℝ J] in
theorem pin (v : Space J) (g : Sphere) (c : Fin 2) :
    K y (v * word J (leaf (g,c))) = χ g.2.val *
      K y (normalize χ v * token J (g.1,U.2,c)) := by
  rw [← hU y (v * _),map_mul,word_leaf,normalize_token,mul_smul_comm,map_smul,smul_eq_mul]

include hχ

omit [Fintype κ] [Algebra ℝ J] in
theorem sink_unit (g : Sphere) (j : ℕ) :
    B^j * χ (F.sink j g).2.val = χ g.2.val := by
  rw [← hχ.pow F.ratio.property,← hχ.mul _ (pow_pos F.ratio.property j) _ (F.sink j g).2.property]
  change χ (Q^j * (bottom F.ratio g j).2.val) = _
  rw [bottom_val,mul_inv_cancel_left₀ (pow_ne_zero _ F.ratio.property.ne')]

include hU in
omit [Fintype κ] [Algebra ℝ J] in
theorem pin_shift (v : Space J) (c : Fin 2) (j n : ℕ) (g : Sphere) :
    B^n * K y (v * word J (leafAt F N (F.sink n g) c)) =
      B^j * (e * K y (v * word J (leaf (F.sink j g,c)))) := by
  rw [leafAt,pin y K hU,pin y K hU,← mul_assoc,Wall.token_unit hχ N,
    mul_left_comm (χ F.ratio.val^j),← mul_assoc (χ F.ratio.val^j),
    sink_unit hχ,mul_assoc]
  rfl

include hU in
omit [Fintype κ] [Algebra ℝ J] in
theorem pin_source (v : Space J) (c : Fin 2) (n : ℕ) (g : Sphere) :
    B^n * K y (v * word J (leafAt F N (F.sink n g) c)) =
      e * K y (v * word J (leaf (g,c))) := by
  rw [leafAt,pin y K hU,pin y K hU,← mul_assoc,Wall.token_unit hχ N,mul_assoc]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Chain
end
