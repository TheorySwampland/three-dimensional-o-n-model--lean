module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Trial.Estimate.Transfer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Sum the first endpoint errors under the actual trial.
Only the sitewise terms see a marginal bound on their window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect.Trial

open Finset MeasureTheory StatisticalMechanics NonGaussian Carrier
open Stress.Fixed (IsBoundedObservable)
open Stress.Fixed.Gap.Report (Test)
open Stress.Fixed.Construction.Mesh.Root
open Block (tile region index)
open Recovery.Letter (Sensor Word)
open Reference (entries Homogeneous)
open Network.Eliminate.Origin.Point.Trim (clip)
open scoped Classical
local notation "Ω" => SpinConfiguration 2

local notation "Test₀" => Stress.Fixed.Gap.Report.Test

namespace Setting

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {L R t u m n r b ℓ d : ℕ} {P : Sensor A 0 L} {κ δ : ℝ} {S T : Finset Site} {i j v : Site}
    {ν : ProbabilityMeasure Ω} {p : Reference.Letters A}
    {μ : Measure (Word A R × Ω)} [IsProbabilityMeasure μ]

variable {h : Reported ν p P κ δ} {a M D : ℝ} {ξ : Word A R → Word A R → ℝ}
    (s : Setting h ℓ m r n R u t a M)

include s

theorem sum_prediction (x : Word A R) (ρ : Measure Ω) [IsFiniteMeasure ρ] :
    |(∫ σ, clippedSum ν P ℓ M n x σ ∂ρ) - windowField (Tier.layers h) (3*ℓ) n x| ≤
      ∑ i ∈ box n, |(∫ σ, clippedAt ν P ℓ M i x σ ∂ρ) - fieldAt (Tier.layers h) (3*ℓ) i x| := by
  unfold clippedSum
  rw [integral_finsetSum _ fun i _ => (s.clipped_test i x).integrable ρ,
    windowField,← sum_sub_distrib]
  exact abs_sum_le_sum_abs _ _

theorem left_error (hD : 0 ≤ D) (hξ : Admissible p m r n D ξ) :
    payment ξ (fun x z => ∫ σ, loss (∑ i ∈ box n, errorAt ν p P u t n ℓ M i x σ)
      ∂draw ν p P u t x z) ≤ D * (countBox R * costBound R a) := by
  let F (i : Site) (x z : Word A R) :=
    ∫ σ, loss (errorAt ν p P u t n ℓ M i x σ) ∂draw ν p P u t x z
  have h₁ (i) (hi : i ∈ box n) : payment ξ (F i) ≤ D * costBound R a :=
    s.left_error_site hD hξ hi
  refine (payment_sum_le hξ.nonneg (box n) F (fun x z _ => ?_) h₁).trans ?_
  · have := s.draw_probability x z
    exact loss_sum_mean (box n) (fun i => errorAt ν p P u t n ℓ M i x)
      (fun i _ => s.error_measurable i x)
  rw [mul_left_comm D]
  exact mul_le_mul_of_nonneg_right (countBox_le s.outside) (mul_nonneg hD s.cost_nonneg)

theorem left_prediction (hD : 0 ≤ D) (hξ : Admissible p m r n D ξ) :
    payment ξ (fun x z => |(∫ σ, clippedSum ν P ℓ M n x σ ∂draw ν p P u t x z) -
      windowField (Tier.layers h) (3*ℓ) n x|) ≤ D * (sumBound R M * costBound R a) := by
  let F (i : Site) (x z : Word A R) := |(∫ σ, clippedAt ν P ℓ M i x σ ∂draw ν p P u t x z) -
    fieldAt (Tier.layers h) (3*ℓ) i x|
  have h₁ (i) (hi : i ∈ box n) : payment ξ (F i) ≤ D * (M * costBound R a) :=
    s.left_prediction_site hD hξ hi
  refine (payment_sum_le hξ.nonneg (box n) F (fun x z _ => ?_) h₁).trans ?_
  · have := s.draw_probability x z
    exact s.sum_prediction x _
  rw [sumBound,mul_assoc (countBox R),mul_left_comm D (countBox R)]
  exact mul_le_mul_of_nonneg_right (countBox_le s.outside)
    (mul_nonneg hD (mul_nonneg (zero_le_one.trans s.threshold) s.cost_nonneg))

end Setting

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect.Trial
end
