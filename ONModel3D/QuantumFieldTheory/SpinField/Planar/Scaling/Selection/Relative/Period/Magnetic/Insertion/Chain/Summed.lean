module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Chain.Compare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Chain.Weighted
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Chain.Initial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Chain.Subtraction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Chain.Inside
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Annulus.Shell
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

/-! Read the shell regularization and every masked shell through the same exterior expansion. -/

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

variable (ha : Ample F N F.bound)
    (r : Expansion F g (clamp F (Book.entry D)) Z O)
    (h : ClearAt F O g)
    (hL : ∀ x, L (normalize χ x) = L x)
    (hs : Mark.Similar L) (hd : ∀ d : Critical.Spacing, Mark.Center L d (χ d.val⁻¹))
    (c : Fin 2)
    (hw : Proper F (Joint.Density.Annulus.plain (O,g,c)))
local notation "C₀" => Joint.Density.Annulus.close
local notation "T₀" => Joint.Density.Annulus.plain

include hf hZ he p₀ ha h

theorem closed_mask (n : ℕ) (m : J)
    (ht : ∀ v, ClearAt F v g → Plain v →
      Total (C₀ F N (v,g,c) n) (I (F.husk N ((v,g,c),n)))
        (total (C₀ F N (v,g,c) n) (I (F.husk N ((v,g,c),n))))) :
    Closed r (masked F N Z I B m (O,g,c) n)
      (fun i => masked F N Z I B m (r.part i,g,c) n) := by
  have hs : MeasurableSet (C₀ F N (O,g,c) n) := by
    rw [pit_band]
    exact band_measurable ..
  have hu := Closed.integral (r := r) (g := I (F.husk N ((O,g,c),n)))
    (v := fun i => I (F.husk N ((r.part i,g,c),n))) hs
    (fun i => ht _ (r.clear i) (r.plain i)) (fun y hy =>
    husk_field b L D y D₁ hf he p₀ hZ K ha.margins h r c n
      (inside_pit (F := F) (w := O) (c := c) (l := n) (N := N) hy))
  have hz : Closed r (Z (F.husk N ((O,g,c),n)))
      (fun i => Z (F.husk N ((r.part i,g,c),n))) :=
    husk_read b L D hf he p₀ hZ ha.margins h r c n
  exact (hu.2.sub (hz.left m)).left (B^n)

include hχ hU hL hw r

theorem closed_unmasked (n : ℕ)
    (ht : ∀ v, ClearAt F v g → Plain v →
      Total (C₀ F N (v,g,c) n) (I (T₀ (v,g,c))) (total (C₀ F N (v,g,c) n) (I (T₀ (v,g,c))))) :
    Closed r (total (C₀ F N (O,g,c) n) (I (T₀ (O,g,c))))
      (fun i => total (C₀ F N (r.part i,g,c) n) (I (T₀ (r.part i,g,c)))) := by
  have hm : MeasurableSet (C₀ F N (O,g,c) n) := by
    rw [pit_band]
    exact band_measurable ..
  exact (Closed.integral (r := r) (g := I (T₀ (O,g,c)))
    (v := fun i => I (T₀ (r.part i,g,c))) hm
    (fun i => ht _ (r.clear i) (r.plain i)) (fun y hy =>
    compare_field b L D y D₁ hf K hZ he p₀ hχ hU ha r h hL c hw
      (inside_pit (F := F) (w := O) (c := c) (l := n) (N := N) hy))).2

include hs hd in
theorem marked_regular (m : J)
    (ht : ∀ v, ClearAt F v g → Plain v →
      Weak.Regular (C₀ F N (v,g,c)) (I (T₀ (v,g,c))) (m * moment L (T₀ (v,g,c)))) :
    Weak.Regular (C₀ F N (O,g,c)) (I (T₀ (O,g,c))) (m * Z (T₀ (O,g,c))) := by
  have hx := Weak.Regular.sum (S := C₀ F N (O,g,c)) univ
    (F := fun i z => r.weight i * I (T₀ (r.part i,g,c)) z)
    (v := fun i => r.weight i * (m * moment L (T₀ (r.part i,g,c))))
    (fun i _ => (ht _ (r.clear i) (r.plain i)).left _)
  refine hx.congr (fun j => by rw [pit_band]; exact band_measurable ..) (fun j y hy =>
    (compare_field b L D y D₁ hf K hZ he p₀ hχ hU ha r h hL c hw
      (inside_pit (F := F) (w := O) (c := c) (l := j) (N := N) hy)).symm) ?_
  rw [compare_pin b L D hf K hZ he p₀ hχ hU ha r h hL hs hd c hw,mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm ..

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Chain
end
