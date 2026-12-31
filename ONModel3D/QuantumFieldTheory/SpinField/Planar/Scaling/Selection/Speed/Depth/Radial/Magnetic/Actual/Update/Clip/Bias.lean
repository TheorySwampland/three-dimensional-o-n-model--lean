module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Response
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ray.Estimate
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! On bounded tests the clipped signed law can be replaced with
the true law. This comparison only uses the contrast moment up to
the radius of the test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Clip

open Finset Reference Meet.Reading
open Meet.Taylor (table)
open Reverse (Test lift)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {p q : Letters A} {s n a k : ℕ} {B D : ℝ}

def Near (hp : ∀ S x, 0 < entries p S x) (F : Reverse.Row A s) (a : ℕ) (D : ℝ) : Prop :=
  ∀ n (h : n ≤ s) (f : Test A n), (∀ x, |f x| ≤ 1) →
    |F (lift h f) - average hp n f| ≤ D*(1+n)^a

theorem average_lift (hq : ∀ S x, 0 < entries q S x) (h : n ≤ s) (f : Test A n) :
    average hq s (lift h f) = average hq n f := by
  rw [average_apply,average_apply]
  exact Chain.Scale.Report.Gain.mean_lift hq (Critical.Cut.box_subset h) f

section

variable {Y : Type} [Fintype Y] [TopologicalSpace Y] [DiscreteTopology Y] [Nonempty Y]
    [MeasurableSpace Y] [BorelSpace Y] {p q : Letters Y}
    (hp : ∀ S x, 0 < entries p S x) (hq : ∀ S x, 0 < entries q S x)

def actual (p : Letters Y) (hq : ∀ S x, 0 < entries q S x) (s : ℕ) :=
  average hq s + Ray.clipped p q hq s

theorem average_sample (n : ℕ) (f : Test Y n) :
    average hq n f = (Actual.Test.sample q hq).law ((Actual.Test.tests Y).expand (box n) f) := by
  let Q := Actual.Test.sample q hq
  rw [average_apply,← Q.total_average (box n)]
  simp_rw [Q.average_expand (show box n ⊆ box n from le_rfl)]
  rfl

theorem actual_lift (h : n ≤ s) (f : Test Y n) :
    actual p hq s (lift h f) = Meet.Correction.signed (Actual.Test.sample q hq)
      (Actual.Test.control hq p (fun _ => 0)) ((Actual.Test.tests Y).expand (box n) f) := by
  rw [actual,LinearMap.add_apply,average_lift,average_sample,Ray.clipped,Reverse.panelAt_lift]
  rfl

theorem bias (hD : 0 ≤ D)
    (h : ∀ j, (((Actual.Test.sample q hq).tower p cubes).law (j+1)).moment k ≤
      ((1+(j:ℝ))^a*D)^k) (s : ℕ) :
    Near hp (actual p hq s) (a*k+1) (4*3^k*D^k) := by
  intro n hn f hf
  let Q := Actual.Test.sample q hq
  rw [actual_lift,average_apply]
  refine (Meet.Correction.bias Q (Actual.Test.control hq p (fun _ => 0))
    (N := n+1) (f := f) hf k).trans ?_
  have hb : ∑ j ∈ range (n+1), ((Q.tower p cubes).law (j+1)).moment k ≤
      (1+n)*((1+(n:ℝ))^a*D)^k := by
    refine (sum_le_sum (g := fun _ => ((1+(n:ℝ))^a*D)^k) ?_).trans_eq ?_
    · intro j hj
      have hj' : j ≤ n := Nat.le_of_lt_succ (mem_range.mp hj)
      refine (h j).trans ?_
      gcongr
    rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,add_comm (n:ℝ)]
  refine (mul_le_mul_of_nonneg_left hb (by positivity)).trans_eq ?_
  rw [pow_succ,pow_mul,mul_pow]
  ring

end
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Clip
end
