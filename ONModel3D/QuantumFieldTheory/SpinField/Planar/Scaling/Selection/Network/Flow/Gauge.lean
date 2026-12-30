module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Coefficient
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-! Change of the unit of a magnetic point, read from two pairs of points, and
the sum of all ladders with the powers of this factor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow

open MeasureTheory Set Filter
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open scoped Topology

/-- A bounded sequence as a table. -/
def tabulate : Seq ℝ →L[ℝ] Table.Map ℕ :=
  LinearMap.mkContinuous
    { toFun := fun x => Table.ofBound (fun n => x n) .of_discrete ‖x‖ x.norm_apply
      map_add' := fun x y => by ext n; rfl
      map_smul' := fun a x => by ext n; rfl } 1 fun x => by
    rw [one_mul]
    exact (Table.norm_le (norm_nonneg x)).mpr x.norm_apply

theorem tabulate_apply (x : Seq ℝ) (n : ℕ) : tabulate x n = x n := rfl

namespace Symbol

variable {A B b C : ℝ} {hb : 0 < b} {o : Sheet A B b} {P : Type*} [MeasurableSpace P]

/-- A quantity which does not depend on the table. -/
def constant (c : P → ℝ) (hc : Measurable c) {K : ℝ} (h : ∀ p, ‖c p‖ ≤ K) : Symbol C hb o P where
  weight := Weight.one
  form _ p := c p
  map _ := Table.ofBound (fun q => c q.2) (hc.comp measurable_snd) K fun q => h q.2
  analytic := analyticAt_const
  eval := .of_forall fun _ u p => by
    rw [Weight.one_level,mul_one]
    rfl

/-- The weighted powers of one quantity. -/
def series (S : Symbol C hb o Unit) (hS : S.weight = Weight.one) {V : Family → ℝ}
    (hV : Steady C hb o V) (θ : ℝ) (h : |θ| * ‖bounded (S.form V) ()‖ < 1) : Symbol C hb o ℕ :=
  S.apply hS hV (f := fun x => tabulate (powers θ (x ()))) (by
    have h₁ : AnalyticAt ℝ (fun x : Table.Map Unit => x ()) (bounded (S.form V)) :=
      (Table.eval ()).analyticAt _
    have h₂ : AnalyticAt ℝ (fun x : Table.Map Unit => powers θ (x ())) (bounded (S.form V)) :=
      (powers_analytic h).comp_of_eq h₁ rfl
    exact (tabulate.analyticAt _).comp h₂)

end Symbol

namespace Frame

variable {κ : Type*} (F : Frame κ) {o : F.Tables} {V : Family → ℝ}

/-- Two points of the same color at distance one with given units. -/
def couple (a a' : Spacing) : Family :=
  ⟨2,fun i => if i = 0 then .inl (0,a,0) else .inl (Pi.single 0 1,a',0)⟩

/-- A negative power of the period. -/
def finer (m : ℕ) : Spacing := ⟨(F.period^m)⁻¹,inv_pos.mpr (pow_pos F.period_pos m)⟩

/-- Two pairs which differ in the unit of the first point. -/
def couples (o : F.Tables) (m : ℕ) : F.Quantity o (Fin 2) :=
  F.scale (F.read o (fun i : Fin 2 => couple (if i = 0 then F.ends.unit else F.finer m * F.ends.unit)
    F.ends.unit) .of_discrete) Weight.one (fun _ => 1) measurable_const

/-- The factor of a point whose unit becomes finer by `m` periods. -/
def gauge (hV : Steady F.cost F.period_pos o V) (m : ℕ)
    (h : bounded ((F.couples o m).form V) 1 ≠ 0) : F.Quantity o Unit :=
  (F.couples o m).through rfl hV (E := ℝ) (fun x => x 0 / x 1)
    (((Table.eval 0).analyticAt _).div ((Table.eval 1).analyticAt _) h)
    fun _ => ContinuousLinearMap.id ℝ ℝ

/-- The kernel which removes the compensation of the ladders and of the powers. -/
def release (n : ℕ) : ℝ := F.ratio.val^n * (4^n * F.ratio.val^(3*(n+1)))⁻¹

theorem ratio_ge : 1 ≤ F.ratio.val := one_le_pow₀ F.period_gt.le

theorem release_bound (n : ℕ) : |F.release n| ≤ (1/4)^n := by
  have h : 0 < F.ratio.val := F.ratio.property
  have h₁ : 0 < F.ratio.val^n := pow_pos h _
  have h₂ : 0 < F.ratio.val^(3*(n+1)) := pow_pos h _
  rw [release,abs_of_nonneg (by positivity),mul_inv,mul_left_comm,one_div,inv_pow]
  refine mul_le_of_le_one_right (by positivity) ?_
  rw [← div_eq_mul_inv,div_le_one h₂]
  exact pow_le_pow_right₀ F.ratio_ge (by omega)

theorem release_summable : Summable fun n => |F.release n| :=
  .of_nonneg_of_le (fun _ => abs_nonneg _) F.release_bound
    (summable_geometric_of_lt_one (by norm_num) (by norm_num))

variable [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]

/-- All ladders with the powers of one factor, followed by the dual matrix. -/
def propagator (S : F.Quantity o (ℕ × (κ × κ))) (hS : S.weight = Weight.one)
    (β : F.Quantity o ℕ) (hβ : β.weight = Weight.one) : F.Quantity o (κ × κ) :=
  Symbol.integral (Measure.count : Measure ℕ)
    ((S.pull (fun q : (κ × κ) × ℕ => (q.2,q.1)) .of_discrete).times
      (β.pull Prod.snd .of_discrete) (Symbol.pull_one hS _ _) (Symbol.pull_one hβ _ _))
    Weight.one rfl (fun q => F.release q.2) .of_discrete
    (K := ∑' n, |F.release n|) (tsum_nonneg fun _ => abs_nonneg _)
    (fun _ => integrable_count_iff.mpr F.release_summable) fun _ => by
      rw [integral_countable (integrable_count_iff.mpr (by
        simpa only [Real.norm_eq_abs,abs_abs] using F.release_summable))]
      refine le_of_eq (tsum_congr fun n => ?_)
      rw [measureReal_def,Measure.count_singleton,ENNReal.toReal_one,one_smul]

end Frame

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow
end
