module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Trial.Estimate.Reading
import Mathlib.Tactic.Linarith

/-! The true joint sample controls both the truncated error in
the exponent and the ordinary error in the clipped prediction. -/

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

theorem error_measurable (i : Site) (x : Word A R) :
    Measurable (errorAt ν p P u t n ℓ M i x) := by
  obtain ⟨_,hb⟩ := rungAt_test (R := R) h ℓ
  exact ((hb i x).1.sub (s.clipped_test i x).1).sub (discrepancy_measurable h _ _ _ _ _ x)

theorem error_joint (i : Site) :
    Measurable (fun q : Word A R × Ω => errorAt ν p P u t n ℓ M i q.1 q.2) :=
  measurable_from_prod_countable_right (s.error_measurable i)

theorem error_average (hi : i ∈ box n) :
    (∫ q, loss (errorAt ν p P u t n ℓ M i q.1 q.2) ∂samples ν p P R) ≤ 12*countBox R*a := by
  let μ := samples ν p P R
  let F (q : Word A R × Ω) := rungAt ν P ℓ i q.1 q.2
  let G (q : Word A R × Ω) := clippedAt ν P ℓ M i q.1 q.2
  let H (q : Word A R × Ω) := discrepancy ν p P u t n ℓ i q.1 q.2
  obtain ⟨_,hf⟩ := rung_joint_test (R := R) h ℓ i
  have hg : Test₀ G M := clip_test (zero_le_one.trans s.threshold) hf.1
  have hh : Measurable H := measurable_from_prod_countable_right (discrepancy_measurable h u t n ℓ i)
  have hi₁ : Integrable (fun q => |F q - G q|) μ := ((hf.integrable μ).sub (hg.integrable μ)).abs
  have hi₂ := (loss_test hh).integrable μ
  refine (integral_mono_of_nonneg (.of_forall fun _ => loss_nonneg _)
    (hi₁.add hi₂) (.of_forall fun q => (loss_sub _ _).trans
      (add_le_add (loss_abs _) le_rfl))).trans ?_
  rw [integral_add' hi₁ hi₂]
  have hd : n+t ≤ n+2*ℓ := by have := s.short; omega
  refine (add_le_add (s.clip_average hi) (cornerMass_loss h s.accurate s.truncates hi hd s.short)).trans ?_
  have hc := countBox_le (show n+2*ℓ ≤ R by have := s.packed; omega)
  have hb : 1 + (8*((box (n+2*ℓ)).card:ℝ) + 3) ≤ 12*countBox R := by
    linarith only [hc,countBox_one R]
  have he := mul_le_mul_of_nonneg_right hb s.nonneg
  rwa [add_mul,one_mul] at he

theorem clip_prediction (hi : i ∈ box n) :
    (∑ x : Word A R, entries p (box R) x *
      |(∫ σ, clippedAt ν P ℓ M i x σ ∂P.posterior ν R x) -
        fieldAt (Tier.layers h) (3*ℓ) i x|) ≤ 2*a := by
  obtain ⟨B,hB⟩ := rungAt_test (R := R) h ℓ
  let F (x : Word A R) := rungAt ν P ℓ i x
  let G (x : Word A R) := clippedAt ν P ℓ M i x
  have ht : Test₀ (fun q : Word A R × Ω => |F q.1 q.2 - G q.1 q.2|) (B+M) := by
    refine ⟨measurable_from_prod_countable_right (fun x =>
      ((hB i x).1.sub (s.clipped_test i x).1).abs),fun q => ?_⟩
    rw [abs_abs]
    exact (abs_sub _ _).trans (add_le_add ((hB i q.1).2 q.2) ((s.clipped_test i q.1).2 q.2))
  have he := (samples_integral ν p P ht).symm.trans_le (s.clip_average hi)
  refine le_trans ?_ ((add_le_add he (s.predicted i hi)).trans_eq (two_mul _).symm)
  rw [← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ((abs_sub_le _ (∫ σ, F x σ ∂P.posterior ν R x) _).trans
    (add_le_add ?_ le_rfl)) (h.entries_pos _ _).le
  rw [abs_sub_comm,← integral_sub ((hB i x).integrable _) ((s.clipped_test i x).integrable _)]
  exact abs_integral_le_integral_abs

end Setting

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect.Trial
end
