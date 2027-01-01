module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Chain.Pin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Chain.Rear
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

/-! Move all unit factors to the crossing before applying the fixed dual matrix. -/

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
local notation "T₀" => Joint.Density.Annulus.plain

def cross (F : Network.Flow.Frame κ) (b : Book κ) (K : Point 2 → Space J →ₗ[J] J) (χ : ℝ → J) (g : Sphere) (c : Fin 2) (j i : ℕ) (y : Point 2) (l : κ) :=
  K y (b.rear J (F.sink j g) l * word J (leaf (F.sink j g,c))) * (χ (F.finer i).val)

include hf hZ he p₀ hχ hU in
theorem crossing (ha : Ample F N F.bound) (hc : ClearAt F O g) (hp : Plain O)
    (c : Fin 2) (hy : y ∈ C₀ F N (O,g,c) n) :
    e * I (T₀ (O,g,c)) y =
      B^n * I (F.husk N ((O,g,c),n)) y +
      ∑ j ∈ range n, ∑ i, stem F N Z B (O,g,c) j i *
        (A *ᵥ cross F b K χ g c (j+1) N.soft y) i := by
  have h₀ := congrArg (B^n * ·) (contact b L (K y) D y D₁ hf hZ he p₀ ha hc hp c hy)
  have ht : Plain (T₀ (O,g,c)) := hp.join (fun _ => rfl)
  rw [field_plain b L D D₁ K ht,Joint.Density.Annulus.plain,word_join,
    ← pin_source y K hχ hU _ c n g,field_legal b L D D₁ hf K
      (ha.margins.husk_proper hf hc c n).legal]
  rw [mul_add,mul_sum] at h₀
  refine h₀.trans (congrArg (fun z => B^n * intensity b L D D₁ K F (F.husk N ((O,g,c),n)) y + z)
    (sum_congr rfl fun j _ => ?_))
  rw [mul_sum]
  have heq : B^n • (fun k => K y (b.rear J (F.sink (j+1) g) k *
        word J (leafAt F N (F.sink n g) c))) =
      B^(j+1) • cross F b K χ g c (j+1) N.soft y := by
    funext i
    simp only [Pi.smul_apply,smul_eq_mul,cross]
    rw [pin_shift y K hχ hU _ c (j+1) n g,mul_comm (χ (F.finer N.soft).val)]
  have hd := congrArg D heq
  rw [map_smul,map_smul] at hd
  refine sum_congr rfl fun i _ => ?_
  have hi := congrFun hd i
  simp only [Pi.smul_apply,smul_eq_mul] at hi
  rw [stem,mul_left_comm,hi,mul_left_comm,mul_assoc,Book.apply_entry]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Chain
end
