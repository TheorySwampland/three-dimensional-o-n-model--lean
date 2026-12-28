module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.High.Increment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Prediction.Budget
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Upper moments under bounded exterior tests. In addition to the
ordinary spatial budget, the squared amplitudes must pay the
constant of the chosen even power in every interior cube. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.High

open MeasureTheory Finset Window.Prediction Window.Prediction.Frame

variable {Ω I ι : Type} [MeasurableSpace Ω] [Fintype ι]
    {T : Frame Ω I ι} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n : ℕ} {G : ℕ → ℝ} {K : ℝ} {x y : I} {R r : ℕ}

structure Ready (n : ℕ) (T : Frame Ω I ι) (μ : Measure Ω) (G : ℕ → ℝ) (K : ℝ)
    (x : I) (R : ℕ) : Prop extends T.Budget μ G K x R where
  degree : 0 < n
  even : Even n
  spent : ∀ y t, T.d x y + t ≤ R → tariff n * (∑ k, T.cost G y t k) ≤ 1/2

omit [IsProbabilityMeasure μ] in
theorem Ready.inner (h : Ready n T μ G K x R) (hr : T.d x y + r ≤ R) :
    Ready n T μ G K y r where
  toBudget := h.toBudget.inner hr
  degree := h.degree
  even := h.even
  spent z t ht := h.spent z t (by have := T.triangle x y z; omega)

omit [IsProbabilityMeasure μ] in
theorem Ready.partial (h : Ready n T μ G K x R) (A : Finset ι) :
    tariff n * (∑ k ∈ A, T.cost G x R k) ≤ 1/2 := by
  have hs : ∑ k ∈ A, T.cost G x R k ≤ ∑ k, T.cost G x R k :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => cost_nonneg ..)
  exact (mul_le_mul_of_nonneg_left hs (tariff_nonneg n)).trans (h.spent x R (by simp [T.self]))

def Forecast (n : ℕ) (T : Frame Ω I ι) (μ : Measure Ω) (G : ℕ → ℝ) (K : ℝ)
    (x : I) (R : ℕ) : Prop :=
  ∀ (A : Finset ι) (c : Fin 2) (Y : Ω → ℝ), Test Y 1 → T.Away x R Y →
    moment μ (T.table A) (fun ω => T.spin x c ω * Y ω) n ≤ (K*G R)^n

omit [IsProbabilityMeasure μ] in
theorem Forecast.single (h : Forecast n T μ G K x R) (A : Finset ι) (c : Fin 2) :
    moment μ (T.table A) (T.spin x c) n ≤ (K*G R)^n := by
  simpa only [mul_one] using h A c (fun _ => 1) ⟨measurable_const, fun _ => (abs_one).le⟩
    (fun _ _ _ => rfl)

omit [IsProbabilityMeasure μ] in
theorem Forecast.multiple (h : Forecast n T μ G K x R) (A : Finset ι) (c : Fin 2)
    {Y : Ω → ℝ} (hy : Test Y (G R)) (he : T.Away x R Y) (hp : 0 < G R) :
    moment μ (T.table A) (fun ω => Y ω * T.spin x c ω) n ≤ (K*G R^2)^n := by
  have hh : Test (fun ω => Y ω / G R) 1 := by
    simpa only [abs_of_pos hp, div_self hp.ne'] using hy.div (G R)
  have ht := h A c _ hh (fun σ τ h => congrArg (· / G R) (he σ τ h))
  have hx : (fun ω => Y ω * T.spin x c ω) =
      fun ω => G R * (T.spin x c ω * (Y ω/G R)) := by
    funext ω
    rw [mul_left_comm, mul_div_cancel₀ _ hp.ne', mul_comm]
  rw [hx, moment_const_mul, abs_of_pos hp]
  exact (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ G R ^ n)).trans_eq
    (by rw [← mul_pow]; congr 1; ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.High
end
