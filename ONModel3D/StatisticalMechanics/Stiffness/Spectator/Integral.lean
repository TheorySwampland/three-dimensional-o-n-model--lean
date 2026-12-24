module

public import ONModel3D.StatisticalMechanics.Stiffness.Spectator.Split
public import ONModel3D.StatisticalMechanics.Stiffness.Spectator.Loop
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! Integrals of the gas over a parameter, and its translation -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Spectator


open scoped ENNReal
open MeasureTheory

variable {L A : Type*} [AddCommMonoid A] {μ : L → A} {ρ : L → ℝ≥0∞} {F : A → ℝ≥0∞}

theorem step_iterate_shift (n : ℕ) (F : A → ℝ≥0∞) (k m : A) :
    (step μ ρ)^[n] (fun m => F (m + k)) m = (step μ ρ)^[n] F (m + k) := by
  induction n generalizing m with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply', step, ih, add_right_comm]

theorem soup_shift (F : A → ℝ≥0∞) (k m : A) :
    soup μ ρ (fun m => F (m + k)) m = soup μ ρ F (m + k) :=
  tsum_congr fun n => by rw [step_iterate_shift]

/-- Two superposed gases read at the sum of their counts. -/
theorem soup_superpose {σ : L → ℝ≥0∞} (F : A → ℝ≥0∞) :
    soup μ (ρ + σ) F 0 = soup μ ρ (fun m => soup μ σ (fun q => F (m + q)) 0) 0 := by
  rw [soup_weight_add]
  refine congrArg (fun G => soup μ ρ G 0) (funext fun m => ?_)
  have h := soup_shift (μ := μ) (ρ := σ) F m 0
  rw [zero_add] at h
  rw [← h]
  simp only [add_comm]

variable {X : Type*} [MeasurableSpace X] {ν : Measure X} [Countable L]

theorem measurable_iterate {F : X → A → ℝ≥0∞} (hF : ∀ m, Measurable fun x => F x m) (n : ℕ) (m : A) :
    Measurable fun x => (step μ ρ)^[n] (F x) m := by
  induction n generalizing m with
  | zero => exact hF m
  | succ n ih =>
    simp only [Function.iterate_succ_apply']
    exact Measurable.tsum fun l => (ih _).const_mul _

theorem measurable_soup {F : X → A → ℝ≥0∞} (hF : ∀ m, Measurable fun x => F x m) (m : A) :
    Measurable fun x => soup μ ρ (F x) m :=
  Measurable.tsum fun n => (measurable_iterate hF n m).const_mul _

theorem lintegral_iterate {F : X → A → ℝ≥0∞} (hF : ∀ m, Measurable fun x => F x m) (n : ℕ) (m : A) :
    ∫⁻ x, (step μ ρ)^[n] (F x) m ∂ν = (step μ ρ)^[n] (fun m => ∫⁻ x, F x m ∂ν) m := by
  induction n generalizing m with
  | zero => rfl
  | succ n ih =>
    simp only [Function.iterate_succ_apply', step]
    rw [lintegral_tsum fun l => ((measurable_iterate hF n _).const_mul _).aemeasurable]
    exact tsum_congr fun l => by rw [lintegral_const_mul _ (measurable_iterate hF n _), ih]

/-- A gas with an integrated observable. -/
theorem lintegral_soup {F : X → A → ℝ≥0∞} (hF : ∀ m, Measurable fun x => F x m) (m : A) :
    ∫⁻ x, soup μ ρ (F x) m ∂ν = soup μ ρ (fun m => ∫⁻ x, F x m ∂ν) m := by
  simp only [soup]
  rw [lintegral_tsum fun n => ((measurable_iterate hF n m).const_mul _).aemeasurable]
  exact tsum_congr fun n => by
    rw [lintegral_const_mul _ (measurable_iterate hF n m), lintegral_iterate hF]

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Spectator
end
