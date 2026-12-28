module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Correlation.Regular
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Signed dyadic variation passes through a positive integral.
The same integrable upper bound controls the missing endpoint. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Correlation

open Filter MeasureTheory
open Reheat.Reconstruction
open Reheat.Reconstruction.Moment (step variation total Regular)
open scoped Topology

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℕ → ℝ} {b : Ω → ℝ} {s t : ℕ → ℝ} {c D : ℝ}

theorem scaled (hs : Regular s D) (hc : 0 ≤ c) (he : ∀ j, t j = c * s j) :
    Regular t (c*D) := by
  have hh (j k : ℕ) : step t j k = c * step s j k := by
    induction k generalizing j with
    | zero => exact he _
    | succ k ih => rw [Moment.next,Moment.next,ih,ih,mul_sub]
  have hv (n j k : ℕ) : variation t n j k = c * variation s n j k := by
    induction n generalizing j k with
    | zero => rw [variation,variation,hh,abs_mul,abs_of_nonneg hc]
    | succ n ih => rw [variation,variation,ih,ih,mul_add]
  refine ⟨fun n => (hv n 0 0).trans_le (mul_le_mul_of_nonneg_left (hs.1 n) hc),?_⟩
  have ht := hs.2.const_mul c
  rw [mul_zero] at ht
  exact ht.congr fun k => (hh 0 k).symm

variable (hf : ∀ j, Integrable (fun x => f x j) μ) (he : ∀ j, s j = ∫ x, f x j ∂μ)
include hf he

theorem integral_step (j k : ℕ) :
    Integrable (fun x => step (f x) j k) μ ∧ step s j k = ∫ x, step (f x) j k ∂μ := by
  induction k generalizing j with
  | zero => exact ⟨hf _,he _⟩
  | succ k ih =>
    simp only [Moment.next,(ih _).2]
    exact ⟨(ih j).1.sub (ih (j+1)).1,(integral_sub (ih j).1 (ih (j+1)).1).symm⟩

theorem integral_variation (n j k : ℕ) :
    Integrable (fun x => variation (f x) n j k) μ ∧
      variation s n j k ≤ ∫ x, variation (f x) n j k ∂μ := by
  induction n generalizing j k with
  | zero =>
    simp only [variation,(integral_step hf he j k).2]
    exact ⟨(integral_step hf he j k).1.abs,abs_integral_le_integral_abs⟩
  | succ n ih =>
    simp only [variation]
    refine ⟨(ih (j+1) k).1.add (ih j (k+1)).1,?_⟩
    rw [integral_add (ih (j+1) k).1 (ih j (k+1)).1]
    exact add_le_add (ih _ _).2 (ih _ _).2

theorem integrated (hb : Integrable b μ) (hr : ∀ᵐ x ∂μ, Regular (f x) (b x)) :
    Regular s (∫ x, b x ∂μ) := by
  constructor
  · intro n
    obtain ⟨h₁,h₂⟩ := integral_variation hf he n 0 0
    exact h₂.trans (integral_mono_ae h₁ hb (hr.mono fun _ h => h.1 n))
  have ht : Tendsto (fun k => ∫ x, step (f x) 0 k ∂μ) atTop (𝓝 (∫ _x, (0:ℝ) ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence b
      (Eventually.of_forall fun k => (integral_step hf he 0 k).1.aestronglyMeasurable)
      (Eventually.of_forall fun k => ?_) hb (hr.mono fun _ h => h.2)
    filter_upwards [hr] with x hx
    rw [Real.norm_eq_abs]
    exact (hx.1.bounds 0 k).1.trans (hx.1.bounds _ _).2
  rw [integral_zero] at ht
  exact ht.congr fun k => (integral_step hf he 0 k).2.symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Correlation
end
