module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Chain.Opening

/-! Open the seam at one marked sphere. Outside that sphere the
unmoved inner state has no missing or closed part. -/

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

open Insertion.Tree.Route (exterior upper_physical lower_physical)
open Insertion.Tree (Context)
variable {n : ℕ} {a : Fin w.1} (hc : Cut F.protect F.ratio.val w g n a) (he : F.ends = b.ends)
local notation "S" => Fin F.ends.count
local notation "P" => Fin F.ends.count × Fin F.ends.count
local notation "R₁" => Template.read L H
local notation "Z" => root b L H D y D₁ (F := F)
local notation "C" => clamp F (Book.entry D)


open Insertion.Tree.Route (fresh)

include hc hf he

theorem moved_at (hy : hit y g = false) (j : κ) :
    (T g).moved j (R (innerPart F.ratio.val g w)).base =
      ∑ i, algebraMap ℝ J (F.ends.left j i) * Z (down F w g i) := by
  have hx : (R (innerPart F.ratio.val g w)).Outside := (fresh T (token J) y hc).2.2 (by rw [hy]; rfl)
  have ht := (lower_physical b L H D D₁ y hc hf he j).2.2
  rw [Context.cap,Branch.openPart,hx.1,hx.2,sub_zero,map_zero,add_zero] at ht
  exact ht

local notation "A₁" => (fun i => L (Branch.base (R (down F w g i))))
local notation "A₂" => (fun i => L (Branch.base (R (up F w g i))))
local notation "Z₁" => (fun i => Z (down F w g i))
local notation "Z₂" => (fun i => Z (up F w g i))

theorem seam_read :
    (R₁).edge (R w) g =
      -(if hit y g then ∑ q : P, C q * (A₁ q.1) * (Z₂ q.2)
        else ∑ q : P, C q * (Z₁ q.1) * (A₂ q.2)) +
      ∑ q : P, clamp F D₁ q * (A₁ q.1) * (A₂ q.2) := by
  have huv := upper_physical b L H D D₁ y hc hf he
  have hdv := lower_physical b L H D D₁ y hc hf he
  refine (Insertion.Tree.Route.seam T (token J) y hc L H).trans ?_
  simp only [neg_mul,sum_add_distrib,sum_neg_distrib]
  refine congrArg₂ (· + ·) (congrArg Neg.neg ?_) ?_
  · cases hy : hit y g
    · simp only [Bool.false_eq_true,ite_false]
      refine Eq.trans ?_ (contract F (Book.entry D) (Z₁) (A₂))
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      exact congrArg (Book.entry D i j * ·) (congrArg₂ (· * ·)
        (moved_at b L H D y D₁ hf hc he hy j) (huv i).1)
    simp only [ite_true]
    refine Eq.trans ?_ (contract F (Book.entry D) (A₁) (Z₂))
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    exact congrArg (Book.entry D i j * ·) (congrArg₂ (· * ·) (hdv j).1 (huv i).2)
  refine Eq.trans ?_ (contract F D₁ (A₁) (A₂))
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  exact (mul_assoc ..).trans (congrArg (D₁ i j * ·) (congrArg₂ (· * ·) (hdv j).1 (huv i).1))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Chain
end
