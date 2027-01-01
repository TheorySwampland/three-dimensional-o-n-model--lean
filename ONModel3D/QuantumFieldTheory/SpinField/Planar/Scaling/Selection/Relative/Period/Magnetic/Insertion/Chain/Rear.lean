module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Chain.Pit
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

/-! A test through the rear wall of the first crossing has the ordinary sample integral at the remaining depth. -/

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

def entryData (F : Network.Flow.Frame κ) (N : Tuning κ) (I₀ : Family → Point 2 → J)
    (c : Fin 2) (n : ℕ) (i : κ) :=
  ∑ k, F.ends.left i k • total (C₀ F N (F.sample N k c) n) (I₀ (T₀ (F.sample N k c)))

variable (c : Fin 2)
variable (hu : ∀ k n, Total (Joint.Density.Annulus.close F N (F.sample N k c) n)
  (field b L D D₁ K F (Joint.Density.Annulus.plain (F.sample N k c)))
  (total (Joint.Density.Annulus.close F N (F.sample N k c) n)
    (field b L D D₁ K F (Joint.Density.Annulus.plain (F.sample N k c)))))

include he hu hK in
theorem rear (hm : Margins F N) (O : Family) (g : Sphere) (hj : j ≤ n) (i : κ) :
    Total (C₀ F N (O,g,c) n)
      (fun y => K y (b.rear J (F.sink j g) i * word J (leaf (F.sink j g,c))))
      (entryData F N I c (n-j) i) := by
  let O₀ := fun k => (F.ends.outer k).at F.ends.unit U
  let G k := I (T₀ (F.sample N k c))
  have H (k : Fin F.ends.count) : Total (C₀ F N (O,U,c) (n-j))
      (fun z => F.ends.left i k • G k z)
      (F.ends.left i k • total (C₀ F N (F.sample N k c) (n-j)) (G k)) :=
    Weak.smul (hu k (n-j)) (F.ends.left i k)
  refine pit_move hj (Weak.sum univ (fun k _ => H k)) ?_
  intro z
  have hh := hK z (F.sink j g) (b.rear J U i * Mark.phi J c)
  rw [map_mul,b.affine_rear,Wall.affine_leaf,Wall.rear he U,sum_mul,map_sum] at hh
  refine hh.trans (sum_congr rfl fun k _ => ?_)
  have hh₀ : T₀ (F.sample N k c) = join (O₀ k) (leaf (U,c)) := by
    rw [Joint.Density.Annulus.plain,Network.Flow.Frame.sample,hm.core_eq]
  unfold G
  rw [hh₀,field_plain b L D D₁ K ((Pattern.plain _ _ _).join (fun _ => rfl)),
    smul_mul_assoc,map_smul,smul_eq_mul,Algebra.smul_def,word_join]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Chain
end
