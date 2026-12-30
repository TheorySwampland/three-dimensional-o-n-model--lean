module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Trial.Calibration.Product

/-! Average calibration on the joint law of the report and spins.
Every bounded observation of the same-word trial can be restored to
the true posterior with a single total variation cost. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect.Trial

open Finset MeasureTheory StatisticalMechanics NonGaussian Carrier
open Stress.Fixed (IsBoundedObservable)
open Stress.Fixed.Gap.Report (Test)
open Stress.Fixed.Construction.Mesh.Root
open Block (tile region index)
open Recovery.Letter (Sensor Word)
open Reference (entries)
open scoped Classical
local notation "Ω" => SpinConfiguration 2

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {L R t u m n : ℕ} {P : Sensor A 0 L} {κ δ : ℝ} {S T : Finset Site} {i j v : Site}
    {ν : ProbabilityMeasure Ω} {p : Reference.Letters A}
    {μ : Measure (Word A R × Ω)} [IsProbabilityMeasure μ]

omit [Nonempty A] in
theorem samples_integral (ν : ProbabilityMeasure Ω) (p : Reference.Letters A)
    (P : Sensor A 0 L) {F : Word A R × Ω → ℝ} {B : ℝ} (hF : Test F B) :
    (∫ q, F q ∂samples ν p P R) =
      ∑ x, entries p (box R) x * ∫ σ, F (x,σ) ∂P.posterior ν R x := by
  rw [Measure.integral_compProd (hF.integrable _),integral_fintype Integrable.of_finite]
  simp only [words_atom,smul_eq_mul]

/-- Single-step estimates on all sites used in the comparison. -/
def Accurate (ν : ProbabilityMeasure Ω) (p : Reference.Letters A) (P : Sensor A 0 L)
    (u t n R : ℕ) (E : ℝ) : Prop :=
  ∀ i ∈ box n, (∫ q, |stepRatio P (samples ν p P R) t (future R u t i) i q.1 q.1 q.2 - 1|
    ∂samples ν p P R) ≤ E

theorem calibration (hν : IsFreeBoundaryState betaChi ν) (h : Reported ν p P κ δ)
    (hu : u ≤ n) (hn : n ≤ R) {E : ℝ} (hE : Accurate ν p P u t n R E) :
    (∑ x, entries p (box R) x * drawLoss ν p P u t x) ≤ 2 * ((box u).card * E) := by
  let μ := samples ν p P R
  let f (i : Site) (x : Word A R) :=
    ∫ σ, |stepRatio P μ t (future R u t i) i x x σ - 1| ∂P.posterior ν R x
  have he (i : Site) (hi : i ∈ box u) : (∑ x, entries p (box R) x * f i x) ≤ E := by
    obtain ⟨_,hb⟩ := step_error_test h μ t (future R u t i) i
    exact (samples_integral ν p P hb).symm.trans_le (hE i (Critical.Cut.box_subset hu hi))
  calc
    _ ≤ ∑ x, 2 * ∑ i ∈ box u, entries p (box R) x * f i x := by
      refine sum_le_sum fun x _ => ?_
      rw [← mul_sum,mul_left_comm]
      exact mul_le_mul_of_nonneg_left (stage_deviation hν h (hu.trans hn) t x)
        (h.entries_pos _ _).le
    _ ≤ _ := by
      rw [← mul_sum,sum_comm]
      exact mul_le_mul_of_nonneg_left ((sum_le_card_nsmul _ _ _ he).trans_eq
        (nsmul_eq_mul _ _)) zero_le_two

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect.Trial
end
