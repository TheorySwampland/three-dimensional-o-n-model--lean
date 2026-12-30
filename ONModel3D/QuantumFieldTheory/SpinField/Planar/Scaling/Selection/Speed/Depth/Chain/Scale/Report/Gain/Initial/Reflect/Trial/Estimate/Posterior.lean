module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Trial.Estimate.Site
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Compare the exterior term with the clipped sum under the
actual posterior. The complete exponent for a word paired with
itself is the sum of its single-cell logarithmic errors. -/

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

theorem self_loss :
    (∫ q, loss (contrast ν p P u t q.1 q.1 q.2) ∂samples ν p P R) ≤ countBox R * (2*a) := by
  let F (i : Site) (q : Word A R × Ω) :=
    score ν p P u t i q.1 q.2 - increment P (Carrier.extend q.1) (future R u t i) i q.2
  have hm (i) : Measurable (F i) :=
    (show Measurable (fun q : Word A R × Ω => score ν p P u t i q.1 q.2) from
      measurable_from_prod_countable_right (score_measurable h u t i)).sub
        (increment_measurable P R (future R u t i) i)
  simp only [contrast_self ν p P s.full t]
  refine (loss_sum_mean (box u) F (fun i _ => hm i)).trans ?_
  refine (sum_le_card_nsmul _ _ (2*a) fun i hi =>
    score_error h s.accurate (Critical.Cut.box_subset s.upper hi)).trans ?_
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (countBox_le s.full) (mul_nonneg zero_le_two s.nonneg)

theorem total_error :
    (∫ q, loss (∑ i ∈ box n, errorAt ν p P u t n ℓ M i q.1 q.2) ∂samples ν p P R) ≤
      countBox R * (12*countBox R*a) := by
  let F (i : Site) (q : Word A R × Ω) := errorAt ν p P u t n ℓ M i q.1 q.2
  refine (loss_sum_mean (ρ := samples ν p P R) (box n) F
    (fun i _ => s.error_joint i)).trans ?_
  refine (sum_le_card_nsmul _ _ _ fun i hi => s.error_average hi).trans ?_
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (countBox_le s.outside)
    (mul_nonneg (mul_nonneg (by norm_num) (zero_le_one.trans (countBox_one R))) s.nonneg)

theorem offset_loss :
    (∑ z, entries p (box R) z * ∫ σ, loss (offset ν p P u t n ℓ z σ - clippedSum ν P ℓ M n z σ)
      ∂P.posterior ν R z) ≤ countBox R * costBound R a := by
  let μ := samples ν p P R
  let F (q : Word A R × Ω) := ∑ i ∈ box n, errorAt ν p P u t n ℓ M i q.1 q.2
  let G (q : Word A R × Ω) := contrast ν p P u t q.1 q.1 q.2
  have hf : Measurable F := Finset.measurable_fun_sum _ fun i _ => s.error_joint i
  have hg : Measurable G := measurable_from_prod_countable_right fun x => contrast_measurable h u t x x
  have he (q : Word A R × Ω) :
      offset ν p P u t n ℓ q.1 q.2 - clippedSum ν P ℓ M n q.1 q.2 = F q - G q := by
    simp only [offset,clippedSum,F,G,errorAt,sum_sub_distrib]
    ring
  have ht : Test₀ (fun q : Word A R × Ω =>
      loss (offset ν p P u t n ℓ q.1 q.2 - clippedSum ν P ℓ M n q.1 q.2)) 1 :=
    loss_test (measurable_from_prod_countable_right fun z =>
      (offset_measurable h _ _ _ _ z).sub (s.sum_test z).1)
  refine (samples_integral ν p P ht).symm.trans_le ?_
  simp only [he]
  have h₁ := (loss_test hf).integrable μ
  have h₂ := (loss_test hg).integrable μ
  refine (integral_mono_of_nonneg (.of_forall fun _ => loss_nonneg _) (h₁.add h₂)
    (.of_forall fun q => loss_sub (F q) (G q))).trans ?_
  rw [integral_add' h₁ h₂]
  refine (add_le_add s.total_error s.self_loss).trans ?_
  rw [← mul_add,costBound]
  apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans (countBox_one R))
  linarith only [le_mul_of_one_le_left s.nonneg (countBox_one R),s.nonneg]

end Setting

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect.Trial
end
