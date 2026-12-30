module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Trial.Draw.Law
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Mixed

/-! The truncated loss avoids any moment requirement for the
logarithm of a trial density. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect.Trial

open Finset MeasureTheory StatisticalMechanics NonGaussian Carrier
open Stress.Fixed (IsBoundedObservable)
open Stress.Fixed.Gap.Report (Test)
open Stress.Fixed.Construction.Mesh.Root
open Block (tile region index)
open Recovery.Letter (Sensor Word)
open scoped Classical
local notation "Ω" => SpinConfiguration 2

def loss (x : ℝ) : ℝ := min 1 |x|

theorem loss_nonneg (x : ℝ) : 0 ≤ loss x := le_min zero_le_one (abs_nonneg _)

theorem loss_one (x : ℝ) : loss x ≤ 1 := min_le_left _ _

theorem loss_abs (x : ℝ) : loss x ≤ |x| := min_le_right _ _

theorem loss_zero : loss 0 = 0 := by rw [loss,abs_zero,min_eq_right zero_le_one]

theorem loss_neg (x : ℝ) : loss (-x) = loss x := by rw [loss,abs_neg]; rfl

theorem loss_add (x y : ℝ) : loss (x+y) ≤ loss x + loss y := Carrier.min_add x y

theorem loss_sub (x y : ℝ) : loss (x-y) ≤ loss x + loss y := by
  rw [sub_eq_add_neg]
  exact (loss_add _ _).trans_eq (by rw [loss_neg])

theorem loss_sum {ι : Type*} (S : Finset ι) (f : ι → ℝ) :
    loss (∑ i ∈ S, f i) ≤ ∑ i ∈ S, loss (f i) := by
  induction S using Finset.induction_on with
  | empty => rw [sum_empty,sum_empty,loss_zero]
  | insert i S hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact (loss_add _ _).trans (add_le_add le_rfl ih)

theorem loss_test {X : Type} [MeasurableSpace X] {F : X → ℝ} (hF : Measurable F) :
    Test (fun x => loss (F x)) 1 :=
  ⟨measurable_const.min hF.abs,fun x =>
    (abs_of_nonneg (loss_nonneg _)).le.trans (loss_one (F x))⟩

theorem loss_sum_mean {X : Type} {ι : Type*} [MeasurableSpace X] {ρ : Measure X} [IsFiniteMeasure ρ]
    (S : Finset ι) (f : ι → X → ℝ) (hf : ∀ i ∈ S, Measurable (f i)) :
    (∫ x, loss (∑ i ∈ S, f i x) ∂ρ) ≤ ∑ i ∈ S, ∫ x, loss (f i x) ∂ρ := by
  have hi (i) (h : i ∈ S) := (loss_test (hf i h)).integrable ρ
  rw [← integral_finsetSum _ hi]
  exact integral_mono_of_nonneg (.of_forall fun _ => loss_nonneg _)
    (integrable_finsetSum _ hi) (.of_forall fun x => loss_sum S fun i => f i x)

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {L R t u m n : ℕ} {P : Sensor A 0 L} {κ δ : ℝ} {S T : Finset Site} {i j v : Site}
    {ν : ProbabilityMeasure Ω} {p : Reference.Letters A}
    {μ : Measure (Word A R × Ω)} [IsProbabilityMeasure μ]

theorem score_loss (h : Reported ν p P κ δ) (μ : Measure (Word A R × Ω)) [IsProbabilityMeasure μ]
    (t : ℕ) (T : Finset Site) (i : Site) (x : Word A R) (σ : Ω) :
    loss (stepScore P μ t T i x σ - increment P (Carrier.extend x) T i σ) ≤
      2 * |stepRatio P μ t T i x x σ - 1| := by
  obtain ⟨_,hb⟩ := stepRatio_bounds h μ t T i
  rw [stepScore_eq h μ t T i x x,sub_self,zero_sub,loss_neg]
  exact Carrier.log_near ((hb x x).2 σ)

theorem stepScore_measurable (h : Reported ν p P κ δ) (μ : Measure (Word A R × Ω))
    [IsProbabilityMeasure μ] (t : ℕ) (T : Finset Site) (i : Site) (x : Word A R) :
    Measurable (stepScore P μ t T i x) := by
  obtain ⟨_,ha⟩ := siteLog_test h.positive h.floor T i
  obtain ⟨_,_,_,hb⟩ := localDensity_bounds μ t h.positive h.floor h.one T i
  exact (ha _).1.sub (hb x).1.1.log

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect.Trial
end
