module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Chain.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Chain.Pin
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

/-! The empty inner chain measures the original ordinary contact even when its nominal outer units are not a legal diagram. -/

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

variable (hc : ClearAt F O g) (hp : Plain O) (ha : Ample F N F.bound)
local notation "T₀" => Joint.Density.Annulus.plain
include hf hχ hc hp

include hU in
theorem initial_field (hm : Margins F N) (c : Fin 2) :
    I (F.husk N ((O,g,c),0)) y = e * I (T₀ (O,g,c)) y := by
  have ho : Plain (T₀ (O,g,c)) := hp.join (fun _ => rfl)
  rw [field_plain b L D D₁ K ho,Joint.Density.Annulus.plain,word_join,
    ← pin_source y K hχ hU _ c 0 g,pow_zero,one_mul,
    field_legal b L D D₁ hf K (hm.husk_proper hf hc c 0).legal,
    intensity,root,husk b L (K y) D y D₁ hf hm hc hp]
  let u := word J O
  let v := word J (leafAt F N (F.sink 0 g) c)
  let x := u * v
  change K y (x - (0 * v + u * 0)) + L (0 * v + u * 0) = K y x
  rw [zero_mul,mul_zero,add_zero,sub_zero,map_zero,add_zero]

include hZ he p₀ ha in
theorem initial_read (c : Fin 2) (hs : Mark.Similar L)
    (hu : ∀ d : Critical.Spacing, Mark.Center L d (χ d.val⁻¹)) :
    Z (F.husk N ((O,g,c),0)) = e * moment L (T₀ (O,g,c)) := by
  have ht := Wall.point hf hs hχ hu he p₀ hZ ha hc hp c 0
  rw [range_zero,sum_empty,add_zero,pow_zero,one_mul] at ht
  exact ht.symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Chain
end
