module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Trial.Estimate.Exterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Trial.Estimate.Left
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Charge the mean of the clipped exterior contribution to the
second word alone, using its full marginal bound. -/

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

theorem true_prediction :
    (∑ z : Word A R, entries p (box R) z *
      |(∫ σ, clippedSum ν P ℓ M n z σ ∂P.posterior ν R z) - windowField (Tier.layers h) (3*ℓ) n z|) ≤
      countBox R * (2*a) := by
  refine (sum_le_sum fun z _ =>
    mul_le_mul_of_nonneg_left (s.sum_prediction z (P.posterior ν R z)) (h.entries_pos _ _).le).trans ?_
  simp only [mul_sum]
  rw [sum_comm]
  refine (sum_le_card_nsmul _ _ _ fun i hi => s.clip_prediction hi).trans ?_
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (countBox_le s.outside) (mul_nonneg zero_le_two s.nonneg)

theorem offset_prediction :
    (∑ z : Word A R, entries p (box R) z *
      |(∫ σ, clippedOffset ν p P u t n ℓ M z σ ∂P.posterior ν R z) -
        windowField (Tier.layers h) (3*ℓ) n z|) ≤
      3 * sumBound R M * (countBox R * costBound R a) := by
  have hu := zero_le_one.trans s.one
  have he := mul_le_mul_of_nonneg_left s.offset_loss (mul_nonneg zero_le_two hu)
  refine le_trans ?_ ((add_le_add he s.true_prediction).trans ?_)
  · rw [mul_sum,← sum_add_distrib]
    refine sum_le_sum fun z _ => ?_
    rw [mul_left_comm (2*sumBound R M),← mul_add]
    exact mul_le_mul_of_nonneg_left ((abs_sub_le _ _ _).trans
      (add_le_add (s.offset_gap z) le_rfl)) (h.entries_pos _ _).le
  have h₁ : 2*a ≤ costBound R a :=
    mul_le_mul_of_nonneg_right (by linarith only [countBox_one R]) s.nonneg
  have h₂ := mul_le_mul_of_nonneg_left h₁ (zero_le_one.trans (countBox_one R))
  have h₃ := le_mul_of_one_le_left
    (mul_nonneg (zero_le_one.trans (countBox_one R)) s.cost_nonneg) s.one
  linarith only [h₂,h₃]

theorem right_prediction (hD : 0 ≤ D) (hξ : Admissible p m r n D ξ) :
    payment ξ (fun x z => |(∫ σ, clippedOffset ν p P u t n ℓ M z σ ∂draw ν p P u t x z) -
      windowField (Tier.layers h) (3*ℓ) n z|) ≤
        D * (3 * sumBound R M * (countBox R * costBound R a)) := by
  let G (z : Word A R) := |(∫ σ, clippedOffset ν p P u t n ℓ M z σ ∂P.posterior ν R z) -
    windowField (Tier.layers h) (3*ℓ) n z|
  have hg (z) : 0 ≤ G z := abs_nonneg _
  refine le_trans ?_ ((hξ.right hg).trans (mul_le_mul_of_nonneg_left s.offset_prediction hD))
  refine payment_mono hξ.nonneg fun x z _ => le_of_eq ?_
  have he := s.offset_read x z (clip (sumBound R M)) (s.offset_test z)
  exact congrArg (fun c => |c - windowField (Tier.layers h) (3*ℓ) n z|) he

end Setting

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect.Trial
end
