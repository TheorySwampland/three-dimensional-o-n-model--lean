module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Chain.Summed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Single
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

/-! Apply the point and compensated forcing equations to a legal contact with arbitrary surrounding marks. -/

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

open Joint.Density.Annulus (Total total)
variable (m : J)
    (h₁ : ∀ v, ClearAt F v g → Plain v →
      Weak.Regular (Joint.Density.Annulus.close F N (v,g,c))
        (field b L D D₁ K F (Joint.Density.Annulus.plain (v,g,c)))
        (m * moment L (Joint.Density.Annulus.plain (v,g,c))))
    (h₂ : ∀ v, ClearAt F v g → Plain v → ∀ j,
      Total (Joint.Density.Annulus.close F N (v,g,c) j) (field b L D D₁ K F (F.husk N ((v,g,c),j)))
        (total (Joint.Density.Annulus.close F N (v,g,c) j) (field b L D D₁ K F (F.husk N ((v,g,c),j)))))
    (h₃ : ∀ v, ClearAt F v g → Plain v →
      Joint.Density.Annulus.Contact F N (moment L) Z (field b L D D₁ K F)
        (χ F.ratio.val) (χ (F.finer N.soft).val) m (Matrix.of (Book.entry D)) (v,g,c))
include hf hZ he p₀ hχ ha h hL hU hw hs hd h₁ h₂ h₃ r

theorem legal_contact :
    Joint.Density.Annulus.Local F N (moment L) Z I B e m A (Wall.pointColumn F L e)
      (O,g,c) (Z (T₀ (O,g,c))) := by
  have hz : Closed r (Z (T₀ (O,g,c))) (fun i => moment L (T₀ (r.part i,g,c))) :=
    compare_pin b L D hf K hZ he p₀ hχ hU ha r h hL hs hd c hw
  have hr := marked_regular b L D D₁ hf K hZ he p₀ hχ hU ha r h hL hs hd c hw m h₁
  have hu (j : ℕ) (k : κ) : Closed r (stem F N Z B (O,g,c) j k)
      (fun i => stem F N Z B (r.part i,g,c) j k) :=
    stem_read b L D hf he p₀ hZ ha.margins h r c j _ k
  have hd' (j : ℕ) (f : ℕ → κ → J) :=
    Closed.sum (range j) (fun l _ => Closed.sum univ (fun k _ => (hu l k).right (f l k)))
  refine ⟨fun j => ?_,fun j => ?_,hr.series⟩
  · have ht : Closed r (Z (F.husk N ((O,g,c),j)))
        (fun i => Z (F.husk N ((r.part i,g,c),j))) :=
      husk_read b L D hf he p₀ hZ ha.margins h r c j
    refine (hz.left e).compare ((ht.left (B^j)).add
      (hd' j (fun _ => A *ᵥ Wall.pointColumn F L e c))) (fun i => ?_)
    have h₀ (u : κ → J) : D u = A *ᵥ u := funext fun k => Book.apply_entry D u k
    have h₄ := Wall.point hf hs hχ hd he p₀ hZ ha (r.clear i) (r.plain i) c j
    simp only [h₀] at h₄
    exact h₄
  have ht := closed_unmasked b L D D₁ hf K hZ he p₀ hχ hU ha r h hL c hw j
    (fun v hv hp => (h₁ v hv hp).exists_integral j)
  have hm := closed_mask b L D D₁ hf K hZ he p₀ (χ := χ) ha r h c j m
    (fun v hv hp => h₂ v hv hp j)
  refine ((ht.sub (hz.left m)).left e).compare (hm.add
    (hd' j (fun k => A *ᵥ input F N (moment L) I e m c (j-(k+1))))) ?_
  exact fun i => h₃ (r.part i) (r.clear i) (r.plain i) j

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Chain
end
