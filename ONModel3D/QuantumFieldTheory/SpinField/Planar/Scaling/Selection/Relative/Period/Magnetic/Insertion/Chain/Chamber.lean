module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Chain.Keep
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Chain.Recenter
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Chain.Contract
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Chain.Root
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Tree.Route.Base
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Tree.Route.Plain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Socket
import Mathlib.Tactic.Abel

/-! Induct on the marks seen from outside an enclosing chamber, at fixed exterior radii. -/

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

open Insertion.Tree.Route.Remote (count_drop count_right)
open Joint.Density.Annulus (remote)
variable {q : Sphere} (hw : Enclosure F w q)

omit [Fintype κ] in
include hc hw in
theorem excludes {N : Tuning κ} {m : ℕ} {y : Point 2} (hy : y ∈ remote F N (w,q) m) :
    hit y g = false := by
  have hs : q.2.val ≤ radius (y-q.1) :=
    le_trans (le_mul_of_one_le_right q.2.property.le (one_le_pow₀ F.period_gt.le))
      ((le_mul_of_one_le_right (mul_pos q.2.property (pow_pos F.period_pos N.hollow)).le
        (one_le_pow₀ F.ratio_ge)).trans hy.1)
  rw [hit,decide_eq_false_iff_not]
  intro he
  have hr := (reach hc hw).trans_le (div_le_self q.2.property.le hc.ratio.one)
  rw [add_comm] at hr
  exact (lt_of_le_of_lt (triangle y g.1 q.1)
    ((add_lt_add_left he _).trans hr)).not_ge hs

omit [Fintype κ] in
include hf in
theorem any_cut (h : Proper F w) (hn : ¬ Plain w) :
    ∃ (a : Fin w.1) (g : Sphere), Cut F.protect F.ratio.val w g 0 a := by
  obtain ⟨a,ha⟩ := not_forall.mp hn
  refine ⟨a,(w.2 a).sphere F.ratio 0,of_fit hf,h.legal,?_⟩
  generalize w.2 a = z at ha ⊢
  rcases z with z|⟨x,r,m⟩
  · exact False.elim (ha rfl)
  exact ⟨r,m,rfl,Nat.zero_le _,rfl⟩

omit [Fintype κ] in
include hf in
theorem chamber (hp : Slot.Placement F (1/3)) (P₀ : Family → Prop)
    (base : ∀ v, Enclosure F v q → Plain v → P₀ v)
    (step : ∀ (v : Family) (j : Fin v.1) (z : Sphere), Enclosure F v q →
      Cut F.protect F.ratio.val v z 0 j →
      P₀ (unmark F.ratio.val F.ratio.property z v) →
      (∀ i, P₀ (up F v z i)) → P₀ v)
    (h : Enclosure F w q) : P₀ w := by
  suffices ∀ m (v : Family), count v.2 < m → Enclosure F v q → P₀ v from
    this _ w (Nat.lt_succ_self _) h
  intro m
  induction m with
  | zero => exact fun _ h => False.elim (Nat.not_lt_zero _ h)
  | succ m ih =>
    intro v hv he
    by_cases h₀ : Plain v
    · exact base v he h₀
    obtain ⟨j,z,hj⟩ := any_cut hf he.proper h₀
    exact step v j z he hj
      (ih _ ((count_drop hj).trans_le (Nat.le_of_lt_succ hv)) (keep_drop hj he))
      (fun i => ih _ ((count_right hj i).trans_le (Nat.le_of_lt_succ hv))
        (keep_up hf hj he hp i))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Chain
end
