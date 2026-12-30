module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Trial.Thin.Fill
import Mathlib.Tactic.Linarith

/-! Logarithmic comparison under a common exterior drawn from the right posterior. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Trial.Thin

open Finset Reference StatisticalMechanics
open Recovery.Letter (Word)
open Reflect (slice partialField windowField)
open Reflect.Trial (Admissible payment payment_mono)
open Meet.Reading (project fiber)
open scoped Classical

open Real (log)

theorem positive_log {X : Type} (S : Finset X) (w g : X → ℝ) {b : ℝ} (a : ℝ)
    (hw : ∀ v ∈ S, 0 ≤ w v) (hg : ∀ v ∈ S, 0 < g v) (hb : 0 < b)
    (ht : ∑ v ∈ S, w v = 1) (ha : ∑ v ∈ S, w v * g v = b) :
    max 0 (a - log b) ≤ ∑ v ∈ S, w v * max 0 (a - log (g v)) := by
  have h : ∑ v ∈ S, w v * log (g v) ≤ log b := by
    calc
      _ ≤ ∑ v ∈ S, w v * (log b + g v / b - 1) := by
        refine sum_le_sum fun v hv => mul_le_mul_of_nonneg_left ?_ (hw v hv)
        have he := Real.log_le_sub_one_of_pos (div_pos (hg v hv) hb)
        rw [Real.log_div (hg v hv).ne' hb.ne'] at he
        linarith only [he]
      _ = _ := by
        simp only [mul_sub,mul_add,mul_one,← mul_div_assoc,sum_sub_distrib,sum_add_distrib,
          ← sum_mul,← sum_div,ht,ha,one_mul,div_self hb.ne',add_sub_cancel_right]
  refine max_le (sum_nonneg fun v hv => mul_nonneg (hw v hv) (le_max_left _ _)) ?_
  calc
    _ ≤ ∑ v ∈ S, w v * (a - log (g v)) := by
      rw [show (∑ v ∈ S, w v * (a - log (g v))) =
        a - ∑ v ∈ S, w v * log (g v) by
          simp only [mul_sub,sum_sub_distrib,← sum_mul,ht,one_mul]]
      exact sub_le_sub_left h _
    _ ≤ _ := sum_le_sum fun v hv => mul_le_mul_of_nonneg_left (le_max_right _ _) (hw v hv)

variable {A : Type} [Fintype A] [MeasurableSpace A] {p : Letters A}
    {R N r n m l : ℕ} {i : Site} {D : ℝ} {ξ : Word A R → Word A R → ℝ}

/-- The extension uses only the true posterior of the right word. -/
def weight (p : Letters A) (z : Word A R) (v : Word A N) : ℝ :=
  entries p (box N) v / entries p (box R) z

omit [Fintype A] in
theorem weight_pos (hp : ∀ S x, 0 < entries p S x) (z : Word A R) (v : Word A N) :
    0 < weight p z v := div_pos (hp _ _) (hp _ _)

variable [MeasurableSingletonClass A]

theorem weight_total (hp : ∀ S x, 0 < entries p S x) (h : box R ⊆ box N) (z : Word A R) :
    ∑ v with project h v = z, weight p z v = 1 := by
  unfold weight
  rw [← sum_div,div_eq_iff (hp _ _).ne',one_mul]
  exact fiber p.toMeasure h z

theorem expectation (hp : ∀ S x, 0 < entries p S x) (h : box R ⊆ box N) (x z : Word A R) :
    ∑ v with project h v = z, weight p z v *
      (entries p (box N) (plug x v) / entries p (box N) v) =
    entries p (box R) x / entries p (box R) z := by
  calc
    _ = ∑ v with project h v = z, entries p (box N) (plug x v) / entries p (box R) z := by
      refine sum_congr rfl fun v _ => ?_
      rw [weight,mul_comm,← mul_div_assoc,div_mul_cancel₀ _ (hp _ v).ne']
    _ = _ := by
      rw [← sum_div,plug_sum h x z (entries p (box N))]
      exact congrArg (· / entries p (box R) z) (fiber p.toMeasure h x)

theorem comparison (hp : ∀ S x, 0 < entries p S x) (h : box R ⊆ box N) (x z : Word A R)
    (a : ℝ) :
    max 0 (a - log (entries p (box R) x / entries p (box R) z)) ≤
    ∑ v with project h v = z,
      weight p z v * max 0 (a - log (entries p (box N) (plug x v) / entries p (box N) v)) :=
  positive_log _ (weight p z) _ a (fun v _ => (weight_pos hp z v).le)
    (fun _ _ => div_pos (hp _ _) (hp _ _)) (div_pos (hp _ _) (hp _ _))
    (weight_total hp h z) (expectation hp h x z)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Trial.Thin
end
