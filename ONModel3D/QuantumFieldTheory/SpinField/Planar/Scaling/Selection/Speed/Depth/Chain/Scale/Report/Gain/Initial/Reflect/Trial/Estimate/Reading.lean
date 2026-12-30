module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Trial.Estimate.Setting

/-! Clip each translated reading separately. Its mean clipping
cost under the true joint sample is paid by the fourth moment. -/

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

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {L R t u m n r b ℓ d : ℕ} {P : Sensor A 0 L} {κ δ : ℝ} {S T : Finset Site} {i j v : Site}
    {ν : ProbabilityMeasure Ω} {p : Reference.Letters A}
    {μ : Measure (Word A R × Ω)} [IsProbabilityMeasure μ]

def clippedAt (ν : ProbabilityMeasure Ω) (P : Sensor A 0 L) (ℓ : ℕ) (M : ℝ)
    (i : Site) (x : Word A R) (σ : Ω) : ℝ := clip M (rungAt ν P ℓ i x σ)

def clippedSum (ν : ProbabilityMeasure Ω) (P : Sensor A 0 L) (ℓ : ℕ) (M : ℝ)
    (n : ℕ) (x : Word A R) (σ : Ω) : ℝ := ∑ i ∈ box n, clippedAt ν P ℓ M i x σ

/-- Local error left after replacing the corner contributions by
the logarithmic score and clipping the translated reading. -/
def errorAt (ν : ProbabilityMeasure Ω) (p : Reference.Letters A) (P : Sensor A 0 L)
    (u t n ℓ : ℕ) (M : ℝ) (i : Site) (x : Word A R) (σ : Ω) : ℝ :=
  rungAt ν P ℓ i x σ - clippedAt ν P ℓ M i x σ - discrepancy ν p P u t n ℓ i x σ

theorem rung_joint_test (h : Reported ν p P κ δ) (ℓ : ℕ) (i : Site) :
    ∃ B, Test₀ (fun q : Word A R × Ω => rungAt ν P ℓ i q.1 q.2) B := by
  obtain ⟨B,hB⟩ := rungAt_test (R := R) h ℓ
  exact ⟨B,measurable_from_prod_countable_right (fun x => (hB i x).1),fun q => (hB i q.1).2 q.2⟩

namespace Setting

variable {h : Reported ν p P κ δ} {a M D : ℝ} {ξ : Word A R → Word A R → ℝ}
    (s : Setting h ℓ m r n R u t a M)

include s

theorem clipped_test (i : Site) (x : Word A R) : Test₀ (clippedAt ν P ℓ M i x) M := by
  obtain ⟨_,hb⟩ := rungAt_test (R := R) h ℓ
  exact clip_test (zero_le_one.trans s.threshold) (hb i x).1

theorem sum_test (x : Word A R) : Test₀ (clippedSum ν P ℓ M n x) (sumBound R M) := by
  refine ⟨Finset.measurable_fun_sum _ fun i _ => (s.clipped_test i x).1,fun σ => ?_⟩
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ M
    fun i _ => (s.clipped_test i x).2 σ).trans ?_)
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (countBox_le s.outside) (zero_le_one.trans s.threshold)

theorem clipped_local (i : Site) : LocalRead (R := R) L (3*ℓ) i (clippedAt ν P ℓ M i) :=
  fun _ _ _ _ hx hs => congrArg (clip M) ((rungAt_local h ℓ i).mono
    (show ℓ+1+7 ≤ 3*ℓ by have := s.large; omega) _ _ _ _ hx hs)

theorem error_local (i : Site) : LocalRead (R := R) L (3*ℓ) i (errorAt ν p P u t n ℓ M i) := by
  intro x z σ τ hx hs
  have ha : ℓ+1+7 ≤ 3*ℓ := by have := s.large; omega
  have hb : t ≤ ℓ := by have := s.short; omega
  rw [errorAt,errorAt,(rungAt_local h ℓ i).mono ha x z σ τ hx hs,
    s.clipped_local i x z σ τ hx hs,
    (discrepancy_local ν p P u n s.interior hb i).mono (by omega : ℓ+1 ≤ 3*ℓ) x z σ τ hx hs]

theorem clip_average (hi : i ∈ box n) :
    (∫ q, |rungAt ν P ℓ i q.1 q.2 - clippedAt ν P ℓ M i q.1 q.2| ∂samples ν p P R) ≤ a := by
  obtain ⟨_,hb⟩ := rung_joint_test (R := R) h ℓ i
  exact clip_mean (zero_lt_one.trans_le s.threshold) hb (s.fourth i hi)

end Setting

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect.Trial
end
