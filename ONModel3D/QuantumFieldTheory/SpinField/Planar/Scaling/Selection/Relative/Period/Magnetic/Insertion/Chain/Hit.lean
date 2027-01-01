module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Annulus
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Couple
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Tree.Route.Base
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Tree.Route.Plain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Socket
import Mathlib.Tactic.Abel

/-! On a contact shell every intervening mark contains the insertion. On an exterior shell every intervening mark misses it. -/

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
local notation "T" => physical b L H D D₁
local notation "R" => sample b L H D D₁ y F

open Joint.Density.Annulus
variable {N : Tuning κ} {n : ℕ} {y}

omit [Fintype κ] in
theorem hit_close {t₀ : Rooted} (hy : y ∈ Joint.Density.Annulus.close F N t₀ n) :
    ∀ j < n, hit y (sphere F.ratio (F.sink n t₀.2.1) j) = true := by
  intro j hj
  rw [hit,decide_eq_true_eq]
  let q := t₀.2.1
  change radius (y - q.1) < (bottom F.ratio q n).2.val * F.ratio.val^j
  have ht : F.pit N q ≤ q.2.val :=
    mul_le_of_le_one_left q.2.property.le (F.finer_le _)
  rw [bottom_val,mul_comm _ q.2.val]
  exact lt_of_lt_of_le hy.2 ((mul_le_mul_of_nonneg_right ht
    (inv_pos.mpr (pow_pos F.ratio.property n)).le).trans
    (le_mul_of_one_le_right (mul_pos q.2.property (inv_pos.mpr (pow_pos F.ratio.property n))).le
      (one_le_pow₀ F.ratio_ge)))

omit [Fintype κ] in
theorem miss_remote {t₀ : Hulled} (hy : y ∈ remote F N t₀ n) :
    ∀ j < n, hit y (sphere F.ratio t₀.2 j) = false := by
  intro j hj
  rw [hit,decide_eq_false_iff_not]
  apply not_lt_of_ge
  change t₀.2.2.val * F.ratio.val ^ j ≤ radius (y - t₀.2.1)
  exact le_trans (mul_le_mul (le_mul_of_one_le_right t₀.2.2.property.le
      (one_le_pow₀ F.period_gt.le)) (pow_le_pow_right₀ F.ratio_ge (hj.le.trans
        (Nat.le_add_right n 0))) (pow_pos F.ratio.property j).le
      (mul_pos t₀.2.2.property (pow_pos F.period_pos N.hollow)).le) hy.1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Chain
end
