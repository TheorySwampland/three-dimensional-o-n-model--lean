module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Chain.Balance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Linearity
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

/-! Subtract exactly the same scalar shell principal from the unmasked and masked renewal identities. -/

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

open Joint.Density.Annulus (inputRow)
local notation "T₀" => Joint.Density.Annulus.plain
variable (m : J) (c : Fin 2)
    (hp : Wall.pointColumn F L (χ (F.finer N.soft).val) c =
      inputRow F N c (fun t => χ (F.finer N.soft).val * moment L (Joint.Density.Annulus.plain t)))

include hp in
omit [Fintype κ] in
theorem input_difference (I₀ : Family → Point 2 → J) (n : ℕ) :
    input F N (moment L) I₀ e m c n =
      e • entryData F N I₀ c n - m • Wall.pointColumn F L e c := by
  funext i
  rw [hp,input,Pi.sub_apply,Pi.smul_apply,Pi.smul_apply,inputRow,entryData,
    smul_eq_mul,smul_eq_mul,mul_sum,mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun k _ => ?_
  rw [Joint.Density.Annulus.near,mul_sub,smul_sub,mul_smul_comm,mul_smul_comm,mul_left_comm m]

omit [Algebra ℝ J] in
theorem dual_difference (v u : κ → J) (i : κ) :
    (A *ᵥ (v - m • u)) i = (A *ᵥ v) i - m * D u i := by
  have ht (w : κ → J) : (A *ᵥ w) i = D w i := (Book.apply_entry D w i).symm
  rw [ht,ht,map_sub,map_smul,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]

local notation "C₀" => Joint.Density.Annulus.close
variable (hu : ∀ k n, Total (Joint.Density.Annulus.close F N (F.sample N k c) n)
  (field b L D D₁ K F (Joint.Density.Annulus.plain (F.sample N k c)))
  (total (Joint.Density.Annulus.close F N (F.sample N k c) n)
    (field b L D D₁ K F (Joint.Density.Annulus.plain (F.sample N k c)))))

include hf hZ he p₀ hχ hU hK hu hp in
theorem renewal (ha : Ample F N F.bound) (hc : ClearAt F O g) (hw : Plain O)
    (ht : ∀ n, Total (C₀ F N (O,g,c) n) (I (T₀ (O,g,c)))
      (total (C₀ F N (O,g,c) n) (I (T₀ (O,g,c)))))
    (hs : Mark.Similar L) (hd : ∀ τ : Critical.Spacing, Mark.Center L τ (χ τ.val⁻¹)) :
    Joint.Density.Annulus.Contact F N (moment L) Z I B e m A (O,g,c) := by
  unfold Joint.Density.Annulus.Contact
  intro n
  have hh := Wall.point hf hs hχ hd he p₀ hZ ha hc hw c n
  have hb := balance b L D D₁ hf K hZ he p₀ hK hχ hU c hu ha hc hw (ht n)
  rw [Joint.Density.Annulus.near,mul_sub,mul_left_comm _ m,hb,hh,masked,mul_sub,mul_left_comm _ m]
  dsimp only
  simp only [input_difference L m c hp I,dual_difference D m,mul_sub,sum_sub_distrib,
    mul_left_comm m,mul_add,mul_sum]
  abel

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Chain
end
