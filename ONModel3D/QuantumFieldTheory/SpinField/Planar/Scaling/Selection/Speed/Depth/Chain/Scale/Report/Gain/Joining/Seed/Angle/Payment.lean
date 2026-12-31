module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Angle.Correction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Transfer each diagonal term from the posterior to the locally
updated law, and charge the exposure of the exterior term. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Angle

open Finset MeasureTheory StatisticalMechanics NonGaussian Carrier
open Stress.Fixed (IsBoundedObservable)
open Stress.Fixed.Gap.Report (Test)
open Stress.Fixed.Construction.Mesh.Root
open Block (tile region index)
open Recovery.Letter (Sensor Word)
open scoped Classical
local notation "Ω" => SpinConfiguration 2

open Recovery.Layer.Band.Tree (combine child)
open Network.Eliminate.Origin.Point.Trim (clip)
open Reflect.Trial (rungAt rungAt_test clip_test)
open Real (exp)
variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {L m R u n t ℓ r : ℕ} {M : ℝ}

namespace Chart

variable (c : Chart A L m R u n t ℓ)

open Reflect.Trial (loss_test)

variable {q : Word (Word A m) R → ℝ} {E : ℝ} {i : Site} {P : Site → Word (Word A m) R → ℝ}

structure Predicted (c : Chart A L m R u n t ℓ) (q : Word (Word A m) R → ℝ)
    (P : Site → Word (Word A m) R → ℝ) (M E : ℝ) : Prop extends c.Joint q E where
  threshold : 1 ≤ M
  clip : ∀ i ∈ box n, ∑ x, q x * ∫ σ, |c.raw i x σ - c.left M i x σ|
    ∂(c.posterior x).toMeasure ≤ M*E
  predict : ∀ i ∈ box n, ∑ x, q x * |(∫ σ, c.left M i x σ ∂(c.posterior x).toMeasure) - P i x| ≤ 2*M*E

def expense (m u n ℓ : ℕ) (M E : ℝ) :=
  2*M*E + (M*E + pieces m n ℓ*E) + (M+1)*(2*((box (combine u m)).card*E))

theorem updated_fee (hM : 0 ≤ M) (ht : t ≤ combine u m) (i : Site) (x : Word (Word A m) R) :
    (c.redraw r ht hM).fee P i (c.newLaw x x) x ≤
      (c.redraw r ht hM).fee P i (c.posterior x) x + (M+1)*c.delay x := by
  let μ := (c.newLaw x x).toMeasure
  let ν := (c.posterior x).toMeasure
  have h₁ : |(∫ σ, c.left M i x σ ∂μ) - ∫ σ, c.left M i x σ ∂ν| ≤ M*c.delay x :=
    (c.exterior.draw_test c.reported c.μ.toMeasure t (flat x) (c.left_test hM i x)).trans
      (mul_le_mul_of_nonneg_left (c.deviation_le x) hM)
  let f (σ : Ω) := Reflect.Trial.loss (c.gap M i x σ)
  have h₂ : (∫ σ, f σ ∂μ) - (∫ σ, f σ ∂ν) ≤ 1*c.delay x :=
    (le_abs_self _).trans ((c.exterior.draw_test c.reported c.μ.toMeasure t (flat x)
      (loss_test (c.gap_measurable hM i x))).trans (mul_le_mul_of_nonneg_left (c.deviation_le x) zero_le_one))
  have h₃ := (abs_sub_le (∫ σ, c.left M i x σ ∂μ) (∫ σ, c.left M i x σ ∂ν) (P i x)).trans
    (add_le_add h₁ le_rfl)
  change |(∫ σ, c.left M i x σ ∂μ) - P i x| + (∫ σ, f σ ∂μ) ≤
    |(∫ σ, c.left M i x σ ∂ν) - P i x| + (∫ σ, f σ ∂ν) + (M+1)*c.delay x
  linarith only [h₂,h₃]

namespace Predicted

variable {c}

theorem original_fee (h : c.Predicted q P M E) (ht : t ≤ combine u m) (hM : 0 ≤ M)
    (hi : i ∈ box n) :
    ∑ x, q x * (c.redraw r ht hM).fee P i (c.posterior x) x ≤
      2*M*E + (M*E + pieces m n ℓ*E) := by
  simp only [Redraw.fee,mul_add,sum_add_distrib]
  exact add_le_add (h.predict i hi) (h.toJoint.gap_bound hi hM (h.clip i hi))

theorem left_fee (h : c.Predicted q P M E) (ht : t ≤ combine u m) (hM : 0 ≤ M)
    (hi : i ∈ box n) :
    ∑ x, q x * (c.redraw r ht hM).fee P i (c.newLaw x x) x ≤ expense m u n ℓ M E := by
  refine (sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
    (c.updated_fee (r := r) (P := P) hM ht i x) (h.original x)).trans ?_
  have he (x) : q x * ((M+1)*c.delay x) = (M+1)*(q x*c.delay x) := mul_left_comm _ _ _
  simp only [mul_add,sum_add_distrib,he,← mul_sum]
  exact add_le_add (h.original_fee (r := r) ht hM hi) (mul_le_mul_of_nonneg_left
    h.toJoint.delay_bound (by positivity))

end Predicted
end Chart
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Angle
end
