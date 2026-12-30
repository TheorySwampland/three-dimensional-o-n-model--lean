module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Trial.Estimate.Site
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Under the same-word trial, the absolute change of each
bounded expectation is paid by the common calibration cost. -/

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

private theorem diagonal_bound {B C : ℝ} (hB : 0 ≤ B) (F : Word A R → Ω → ℝ)
    (G : Word A R → ℝ) (hF : ∀ x, Test₀ (F x) B)
    (hG : (∑ x, entries p (box R) x * |(∫ σ, F x σ ∂P.posterior ν R x) - G x|) ≤ C) :
    (∑ x, entries p (box R) x * |(∫ σ, F x σ ∂draw ν p P u t x x) - G x|) ≤
      B * (2*(countBox R*a)) + C := by
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left s.average_calibration hB) hG)
  rw [mul_sum,← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  rw [mul_left_comm B,← mul_add]
  exact mul_le_mul_of_nonneg_left ((abs_sub_le _ _ _).trans
    (add_le_add (draw_test h u t x (hF x)) le_rfl)) (h.entries_pos _ _).le

theorem diagonal_error (hi : i ∈ box n) :
    (∑ x : Word A R, entries p (box R) x *
      ∫ σ, loss (errorAt ν p P u t n ℓ M i x σ) ∂draw ν p P u t x x) ≤ costBound R a := by
  let F (x : Word A R) (σ : Ω) := loss (errorAt ν p P u t n ℓ M i x σ)
  have hf (x) : Test₀ (F x) 1 := loss_test (s.error_measurable i x)
  have he := (samples_integral ν p P (loss_test (s.error_joint i))).symm.trans_le (s.error_average hi)
  have hn (x : Word A R) (ρ : Measure Ω) : |(∫ σ, F x σ ∂ρ) - 0| = ∫ σ, F x σ ∂ρ := by
    rw [sub_zero,abs_of_nonneg (integral_nonneg fun _ => loss_nonneg _)]
  have hh := s.diagonal_bound (C := 12*countBox R*a) zero_le_one F (fun _ => 0) hf (by
    simp only [hn]
    exact he)
  simp only [hn,one_mul] at hh
  refine hh.trans ?_
  unfold costBound
  linarith only [mul_nonneg (zero_le_one.trans (countBox_one R)) s.nonneg]

theorem diagonal_prediction (hi : i ∈ box n) :
    (∑ x : Word A R, entries p (box R) x *
      |(∫ σ, clippedAt ν P ℓ M i x σ ∂draw ν p P u t x x) -
        fieldAt (Tier.layers h) (3*ℓ) i x|) ≤ M * costBound R a := by
  have hm := zero_le_one.trans s.threshold
  refine (s.diagonal_bound hm _ _ (s.clipped_test i) (s.clip_prediction hi)).trans ?_
  have ha := mul_nonneg hm (mul_nonneg (zero_le_one.trans (countBox_one R)) s.nonneg)
  have he := le_mul_of_one_le_left s.nonneg
    (one_le_mul_of_one_le_of_one_le s.threshold (countBox_one R))
  unfold costBound
  linarith only [ha,he]

end Setting

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect.Trial
end
