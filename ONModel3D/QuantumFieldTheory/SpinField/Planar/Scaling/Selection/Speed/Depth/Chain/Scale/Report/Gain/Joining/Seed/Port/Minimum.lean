module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Port.View
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Port.Shield
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Small windows need no screening estimate. A constant predictor
and the unit bound suffice even on vanishing conditional rows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Port

open Finset MeasureTheory ProbabilityTheory StatisticalMechanics
open Shield.Raw (Weight Evidence Draw)
open Posterior
open Recovery.Letter (Sensor Word)
open Shield.Frontier (Reads Compare)
local notation "Ω" => SpinConfiguration 2
open scoped Classical ProbabilityTheory

open Carrier
open Shield.Frontier (Display slice)
variable {X Y Z A : Type} [Fintype X] [MeasurableSpace Z]
    {r : Z → X} {b : X → Y} {p : X → ℝ} {f : Z → ℝ} {ε : ℝ}
    {μ : Measure Z} [IsProbabilityMeasure μ]

theorem short_view (h : Display μ r p) (hε : 1 ≤ ε) : Barrier μ r p b f ε := by
  intro g _ M hM hg
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hε (by positivity : 0 ≤ 2*M))
  rw [mul_one]
  conv_rhs => rw [← one_mul (2*M),← h.normal,sum_mul]
  refine sum_le_sum fun x _ => ?_
  rcases (h.nonneg x).eq_or_lt with hx|hx
  · rw [← hx,zero_mul,zero_mul]
  have : IsProbabilityMeasure (slice μ r id x) := prob h id hx
  have : IsProbabilityMeasure (slice μ r b (b x)) := prob h b hx
  rw [two_mul]
  exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans
    (add_le_add (hg.mean _) (hg.mean _))) hx.le

variable [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {R L t n : ℕ} {P : Sensor A 0 L} {ν : Measure (Word A R × Ω)} [IsProbabilityMeasure ν]

omit [MeasurableSingletonClass A] in
theorem short_pin (hε : 1 ≤ ε) : Shielded P ν t n ε := by
  refine fun _ _ => ⟨fun _ _ _ => 0,fun _ _ _ =>
    ⟨fun _ => 1,⟨1,measurable_const,fun _ => abs_one.le⟩,?_,?_⟩⟩
  · simpa using hε
  intro q f hf _
  rw [sub_zero]
  exact hf.mean _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Port
end
