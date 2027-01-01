module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Chain.Far
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Chain.Crossing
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

/-! Pass a matrix and a unit through weak annular integrals. -/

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

omit [Fintype κ] in
theorem peel_unit {s : Set (Point 2)} {f g h : Point 2 → J} {v z a : J}
    (hs : MeasurableSet s) (hf : Total s f v) (hg : Total s g z) (ha : IsUnit a)
    (he : ∀ y ∈ s, f y = a * h y + g y) :
    v = a * total s h + z := by
  have ht := Weak.add hf (Weak.left hg (-1))
  have hk : Total s (fun y => a * h y) (v + -1*z) := Weak.congr ht hs fun y hy => by
    rw [he _ hy,neg_one_mul,add_neg_cancel_right]
  obtain ⟨d,rfl⟩ := ha
  have hj : Total s h (↑d⁻¹ * (v + -1*z)) :=
    Weak.congr (Weak.left hk ↑d⁻¹) hs fun _ _ => d.inv_mul_cancel_left _
  rw [hj.eq,d.mul_inv_cancel_left,neg_one_mul,add_assoc,neg_add_cancel,add_zero]

theorem sum_dual {s : Set (Point 2)} {f : Point 2 → κ → J} {v : κ → J}
    (h : ∀ i, Total s (fun z => f z i) (v i)) (i : κ) :
    Total s (fun y => (A *ᵥ f y) i) ((A *ᵥ v) i) :=
  Weak.sum univ fun j _ => Weak.left (h j) (Book.entry D i j)

local notation "C₀" => Joint.Density.Annulus.close
local notation "T₀" => Joint.Density.Annulus.plain

variable (c : Fin 2)
variable (hu : ∀ k n, Total (Joint.Density.Annulus.close F N (F.sample N k c) n)
  (field b L D D₁ K F (Joint.Density.Annulus.plain (F.sample N k c)))
  (total (Joint.Density.Annulus.close F N (F.sample N k c) n)
    (field b L D D₁ K F (Joint.Density.Annulus.plain (F.sample N k c)))))

include hf hZ he p₀ hχ hU hK hu in
theorem balance (ha : Ample F N F.bound) (hc : ClearAt F O g) (hp : Plain O)
    (hw : Total (C₀ F N (O,g,c) n) (I (T₀ (O,g,c)))
      (total (C₀ F N (O,g,c) n) (I (T₀ (O,g,c))))) :
    e * total (C₀ F N (O,g,c) n) (I (T₀ (O,g,c))) =
      B^n * total (C₀ F N (O,g,c) n) (I (F.husk N ((O,g,c),n))) +
      ∑ j ∈ range n, ∑ i, stem F N Z B (O,g,c) j i *
        (A *ᵥ (e • entryData F N I c (n-(j+1)))) i := by
  have hs : MeasurableSet (C₀ F N (O,g,c) n) := by
    rw [pit_band]
    exact band_measurable ..
  have hh (j : ℕ) (hj : j ∈ range n) (k : κ) :
      Total (C₀ F N (O,g,c) n) (fun z => cross F b K χ g c (j+1) N.soft z k)
        ((e • entryData F N I c (n-(j+1))) k) := by
    rw [Pi.smul_apply,smul_eq_mul,mul_comm]
    exact Weak.right (rear b L D D₁ K he hK c hu ha.margins O g (mem_range.mp hj) k) _
  have ht j hj i := Weak.left (sum_dual D (f := cross F b K χ g c (j+1) N.soft)
      (v := e • entryData F N I c (n-(j+1))) (hh j hj) i) (stem F N Z B (O,g,c) j i)
  exact peel_unit hs (Weak.left hw e)
    (Weak.sum (range n) (fun j hj => Weak.sum univ (fun i _ => ht j hj i)))
    ((hχ.unit F.ratio.property).pow n)
    (fun y hy => crossing b L D y D₁ hf K hZ he p₀ hχ hU ha hc hp c hy)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Chain
end
