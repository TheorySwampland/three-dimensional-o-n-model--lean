module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Floor.Change
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Tilt.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Pointwise stability under a single mother-cell transposition.
The microscopic tilt changes by at most a factor three. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Floor

open Finset MeasureTheory Filter Reference
open Meet.Reading (event measurable_event project)
open Recovery.Letter (Word)
open scoped Classical ENNReal symmDiff

open Recovery.Layer.Band.Tree (group grouped grouped_mass)
open Angle (flat tilt)
open Real (exp)
open Stress.Fixed (IsBoundedObservable)
local notation "Ω" => SpinConfiguration 2

def floor (κ : ℝ) (m : ℕ) := κ^(box m).card / 3

theorem floor_pos {κ : ℝ} (hκ : 0 < κ) (m : ℕ) : 0 < floor κ m := by unfold floor; positivity

variable {A X : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [MeasurableSpace X] {m R u L : ℕ} {κ : ℝ} {v : Site} {e : Experiment (Word A m) X}
    (b : Tilt.Field e v R u L)

def fragment (σ : Ω) (i : Site) (a : Word A m) :=
  exp (b.W i a) * ((grouped b.P m).read σ i).mass a

theorem fragment_pos (σ : Ω) (i : Site) (a : Word A m) : 0 < fragment b σ i a :=
  mul_pos (Real.exp_pos _) (((grouped b.P m).read σ i).positive _)

theorem fragment_bound (hκ : 0 < κ) (hb : κ ≤ b.κ)
    (hw : ∀ i ∈ box R, ∀ a, exp (b.W i a) ∈ Set.Icc (1/2:ℝ) (3/2))
    (σ : Ω) (i : ↥(box R)) (a a' : Word A m) :
    floor κ m * fragment b σ i.val a' ≤ fragment b σ i.val a := by
  have hl : κ^(box m).card ≤ ((grouped b.P m).read σ i.val).mass a := by
    change _ ≤ ∏ j : ↥(box m), (b.P.read σ (Recovery.Layer.Band.Tree.child m i.val j)).mass (a j)
    simpa only [prod_const,card_univ,Fintype.card_coe] using
      prod_le_prod₀ (s := (univ : Finset ↥(box m))) (f := fun _ => κ)
        (g := fun j => (b.P.read σ (Recovery.Layer.Band.Tree.child m i.val j)).mass (a j))
        (fun _ _ => hκ.le) (fun _ _ => hb.trans (b.reported.floor _ _ _))
  have hu : fragment b σ i.val a' ≤ 3/2 :=
    (mul_le_of_le_one_right (Real.exp_pos _).le (((grouped b.P m).read σ i.val).le_one _)).trans
      (hw _ i.property _).2
  refine (mul_le_mul_of_nonneg_left hu (floor_pos hκ _).le).trans ?_
  rw [show floor κ m * (3/2) = 1/2 * κ^(box m).card by unfold floor; ring]
  exact mul_le_mul (hw _ i.property _).1 hl (by positivity) (Real.exp_pos _).le

theorem weight (σ : Ω) (x : Word (Word A m) R) :
    exp (tilt b.W R x) * b.P.weight (flat x) σ =
      ∏ i : ↥(box R), fragment b σ i.val (x i) := by
  have he := grouped_mass b.P σ (flat x)
  rw [show group A R m (flat x) = x from (group A R m).apply_symm_apply x] at he
  rw [← he,tilt,← sum_coe_sort,Real.exp_sum]
  unfold fragment
  rw [prod_mul_distrib]
  exact congrArg (· * (grouped b.P m).weight x σ)
    (prod_congr rfl fun i _ => by rw [Carrier.extend,dite_eq_left i.property])

theorem weight_compare (hκ : 0 < κ) (hb : κ ≤ b.κ)
    (hw : ∀ i ∈ box R, ∀ a, exp (b.W i a) ∈ Set.Icc (1/2:ℝ) (3/2))
    (σ : Ω) (i : ↥(box R)) (a a' : Word A m) (x : Word (Word A m) R) :
    floor κ m * (exp (tilt b.W R (swap i.val a a' x)) * b.P.weight (flat (swap i.val a a' x)) σ) ≤
      exp (tilt b.W R x) * b.P.weight (flat x) σ := by
  let y := swap i.val a a' x
  rw [weight b,weight b,← mul_prod_erase _ _ (mem_univ i),← mul_prod_erase _ (fun j =>
    fragment b σ j.val (x j)) (mem_univ i),← mul_assoc]
  have h : (∏ j ∈ univ.erase i, fragment b σ j.val (y j)) =
      ∏ j ∈ univ.erase i, fragment b σ j.val (x j) := by
    refine prod_congr rfl fun j hj => ?_
    have hj' : j.val ≠ i.val := fun h => (mem_erase.mp hj).1 (Subtype.ext h)
    rw [show y j = x j from ite_eq_right hj']
  refine mul_le_mul (fragment_bound b hκ hb hw σ i _ _) h.le ?_ (fragment_pos b _ _ _).le
  exact prod_nonneg fun _ _ => (fragment_pos b _ _ _).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Floor
end
