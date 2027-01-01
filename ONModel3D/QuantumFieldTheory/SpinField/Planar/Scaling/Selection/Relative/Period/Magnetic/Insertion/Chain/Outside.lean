module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Chain.Center
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Chain.Recenter
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Annulus.Sum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Tree.Route.Base
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Tree.Route.Plain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Socket
import Mathlib.Tactic.Abel

/-! The remote band avoids every ordinary pin, including those of a sample socket. -/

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

open Joint.Density.Annulus (Total total remote outer far near)
open Letter.Period.Magnetic.Short (locations)
open Network.Flow.Mark (Interior moment)
open Module
variable (K : Point 2 → Space J →ₗ[J] J)
    (K₀ : Family → Point 2 → J)
    (hk : ∀ {O : Family}, Interior O → ∀ y, (∀ i, locations O i ≠ y) → K y (word J O) = K₀ O y)
    (ht : ∀ {O : Family}, Interior O → ∀ {x : Point 2} {a b : ℝ},
      (∀ y, a ≤ radius (y-x) → radius (y-x) ≤ b → ∀ i, locations O i ≠ y) →
      Total (band x a b) (K₀ O) (total (band x a b) (K₀ O)))
    {N : Tuning κ} {n : ℕ}
local notation "B₀" => F.ratio.val
local notation "I" => field b L D D₁ K F
local notation "C₀" => Joint.Density.Annulus.close
local notation "T₀" => Joint.Density.Annulus.plain

include hk ht in
theorem field_band (ho : Interior O) {x : Point 2} {a a' : ℝ}
    (h : ∀ y, a ≤ radius (y-x) → radius (y-x) ≤ a' → ∀ i, locations O i ≠ y) :
    Total (band x a a') (I O) (total (band x a a') (K₀ O)) := by
  rw [field_plain b L D D₁ K ho.1]
  exact Weak.congr (ht ho h) (band_measurable ..)
    fun y hy => (hk ho y (h y hy.1 hy.2.le)).symm

def edgeRadius (F : Network.Flow.Frame κ) (N : Tuning κ) (g : Sphere) (j : ℕ) :=
  g.2.val * F.period^N.hollow * F.ratio.val^j

omit [Fintype κ] in
theorem edge_mono (F : Network.Flow.Frame κ) (N : Tuning κ) (g : Sphere) :
    Monotone (edgeRadius F N g) := fun _ _ h =>
  mul_le_mul_of_nonneg_left (pow_le_pow_right₀ F.ratio_ge h)
    (mul_pos g.2.property (pow_pos F.period_pos _)).le

omit [Fintype κ] in
include hf in
theorem edge_gap (N : Tuning κ) (h : Enclosure F w g) (i : Fin w.1) :
    radius (locations w i - g.1) < edgeRadius F N g 0 := by
  have hs := h.inside i
  have ht := (lt_add_of_pos_right _ (mul_pos hf.pos ((w.2 i).last_pos F.ratio_ge))).trans hs
  rw [edgeRadius,pow_zero,mul_one]
  exact ht.trans_le ((div_le_self g.2.property.le hf.one).trans
    (le_mul_of_one_le_right g.2.property.le (one_le_pow₀ F.period_gt.le)))

include hf hk ht

theorem remote_total (N : Tuning κ) (h : Enclosure F w g) (hp : Plain w) (n : ℕ) :
    Total (remote F N (w,g) n) (I w) (total (remote F N (w,g) n) (K₀ w)) := by
  rw [exterior_band]
  refine field_band b L D D₁ K K₀ hk ht (Mark.plain_interior hf h.proper.legal hp) ?_
  intro y hy _ i hi
  rw [← hi] at hy
  exact ((edge_gap hf N h i).trans_le (edge_mono F N g (Nat.zero_le n))).not_ge hy

theorem remote_sum (N : Tuning κ) (h : Enclosure F w g) (hp : Plain w) (μ : Dual ℝ J)
    (hs : ∀ {O : Family}, Interior O → ∀ {u : ℕ → ℝ}, Monotone u → ∀ {x : Point 2},
      (∀ i, radius (locations O i - x) < u 0) →
      Summable fun j => μ (total (band x (u j) (u (j+1))) (K₀ O))) :
    Summable fun n => μ (far F N I (w,g) n) := by
  refine (hs (Mark.plain_interior hf h.proper.legal hp)
    (edge_mono F N g) (edge_gap hf N h)).congr fun n => ?_
  exact congrArg μ (remote_total b L D D₁ hf K K₀ hk ht N h hp n).eq.symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Chain
end
