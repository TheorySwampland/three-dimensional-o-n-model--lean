module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Chain.Limb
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

/-! Renewal of the actual distant shell, including the socket at each inner template. -/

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

open Network.Flow.Frame (unit)
local notation "U" => Network.Flow.Frame.unit
local notation "I" => field b L D D₁ K F

omit [Fintype κ] in
theorem peel_total {s : Set (Point 2)} {f g h : Point 2 → J} {v z : J}
    (hs : MeasurableSet s) (hf : Total s f v) (hg : Total s g z)
    (he : ∀ y ∈ s, f y = h y + g y) :
    v = total s h + z := by
  have ht := Weak.add hf (Weak.left hg (-1))
  have hk : Total s h (v + -1*z) := Weak.congr ht hs fun a ha => by
    rw [he _ ha,neg_one_mul,add_neg_cancel_right]
  rw [hk.eq,neg_one_mul,add_assoc,neg_add_cancel,add_zero]

variable (hu : ∀ k n, Total (outer F N n) (field b L D D₁ K F (F.lowWord k))
    (total (outer F N n) (field b L D D₁ K F (F.lowWord k))))
include hf he hZ p₀ hu hK

theorem distant (hc : Enclosure F w g) (hp : Plain w)
    (hw : ∀ n, Total (remote F N (w,g) n) (I w) (far F N I (w,g) n)) :
    Joint.Density.Annulus.Remote F N Z I A (w,g) := by
  intro m
  have hs : MeasurableSet (remote F N (w,g) m) := by
    rw [exterior_band]
    exact band_measurable ..
  have hk (l : ℕ) (hl : l ∈ range m) (i : κ) :=
    Weak.left (limb b L D D₁ K he hK hu w g (mem_range.mp hl) i)
      ((A *ᵥ crown F Z (w,g) l) i)
  exact peel_total hs (hw m)
    (Weak.sum (range m) (fun l hl => Weak.sum univ (fun i _ => hk l hl i)))
    (fun _ hy => field_exterior b L D D₁ hf K hZ he p₀ hc hp hy)

theorem distant_unit : Joint.Density.Annulus.Unit F N Z I A := by
  intro k m
  have he₀ := core_enclosure hf p₀ (q := U) ⟨0,(zpow_zero _).symm⟩ k
  have ht : ∀ n, Total (remote F N (Joint.Density.Annulus.socket F k) n)
      (I (F.lowWord k)) (far F N I (Joint.Density.Annulus.socket F k) n) := by
    intro j
    rw [far,socket_unit]
    exact hu k j
  have hr := distant b L D D₁ hf K hZ he p₀ hK hu he₀ (F.lowWord_plain k) ht m
  change far F N I (Joint.Density.Annulus.socket F k) m =
    wrapped F N I (Joint.Density.Annulus.socket F k) m + _ at hr
  rw [far,wrapped,socket_unit] at hr
  exact hr

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Chain
end
