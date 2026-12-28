module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Difference
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Expansion
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic.Positivity

/-! The smoothing error in the integral of the absolute value uses
only mixed forward differences on the cube already reached by the
signed kernel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing

open MeasureTheory StatisticalMechanics Finset
open StatisticalMechanics.PhaseDiagram.Pressure (box_mem_iff)

variable {X : Type*} [MeasurableSpace X] {b s : ℕ} {A : ℝ}

theorem centered_le (b : ℕ) (hs : 1 ≤ s) (f : Site → ℝ) :
    |K b s f - f 0| ≤ ((box (s-1)).card:ℝ)⁻¹ *
      ∑ u ∈ box (s-1), |((fwdDiff u)^[b] f) 0| := by
  rw [centered b hs,abs_mul,abs_of_pos (inv_pos.mpr (card_pos hs))]
  refine mul_le_mul_of_nonneg_left ?_ (inv_pos.mpr (card_pos hs)).le
  refine (abs_sum_le_sum_abs ..).trans_eq (sum_congr rfl fun u _ => ?_)
  simp only [abs_mul,abs_neg,abs_pow,abs_one,one_pow,one_mul]

theorem integrable_K (b s : ℕ) {μ : Measure X} {F : Site → X → ℝ}
    (hF : ∀ z, Integrable (F z) μ) :
    Integrable (fun a => K b s (fun x => F x a)) μ :=
  integrable_finsetSum _ fun x _ => (hF x).const_mul (w b s x)

theorem error_integrable (b : ℕ) (hs : 1 ≤ s) (μ : Measure X) (F : Site → X → ℝ)
    (hF : ∀ z, Integrable (F z) μ) (hA : 0 ≤ A)
    (h : ∀ L, L.length = b → ∀ z ∈ box (b*s),
      (∫ a, |mixed L (fun x => F x a) z| ∂μ) ≤ A) :
    (∫ a, |K b s (fun x => F x a) - F 0 a| ∂μ) ≤ mass b * (s:ℝ)^b * A := by
  let G (u : Site) (a : X) := |((fwdDiff u)^[b] (fun x => F x a)) 0|
  have hg : ∀ u, Integrable (G u) μ := fun u => (integrable_iter hF u b 0).abs
  have h₀ : (0 : Site) ∈ box 0 := (box_mem_iff ..).mpr fun i => by simp
  have hb (u : Site) (hu : u ∈ box (s-1)) :
      (∫ a, G u a ∂μ) ≤ (3 * (s:ℝ))^b * A := by
    have hu' : u ∈ box s := by
      refine (box_mem_iff ..).mpr fun i => ?_
      have := (box_mem_iff ..).mp hu i
      omega
    exact repeat_bound hF hA h₀ hu' (by rwa [zero_add])
  refine (integral_mono (μ := μ) ((integrable_K b s hF).sub (hF 0)).abs
    ((integrable_finsetSum (box (s-1)) (fun u _ => hg u)).const_mul
      (((box (s-1)).card:ℝ)⁻¹)) (fun a => centered_le b hs (fun x => F x a))).trans ?_
  rw [integral_const_mul,integral_finsetSum _ (fun u _ => hg u)]

  refine (mul_le_mul_of_nonneg_left (sum_le_sum hb) (inv_pos.mpr (card_pos hs)).le).trans ?_
  rw [sum_const,nsmul_eq_mul,inv_mul_cancel_left₀ (card_pos hs).ne',mul_pow]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (scale_bound b) (by positivity)) hA

theorem error [TopologicalSpace X] [CompactSpace X] [OpensMeasurableSpace X]
    {b s : ℕ} (_hb : 1 ≤ b) (hs : 1 ≤ s) (μ : Measure X) [IsFiniteMeasure μ]
    (F : Site → X → ℝ) (hF : ∀ z, Continuous (F z)) (hA : 0 ≤ A)
    (h : ∀ L, L.length = b → ∀ z ∈ box (b*s),
      (∫ a, |mixed L (fun x => F x a) z| ∂μ) ≤ A) :
    (∫ a, |K b s (fun x => F x a) - F 0 a| ∂μ) ≤ mass b * (s:ℝ)^b * A :=
  error_integrable b hs μ F (fun z =>
    (hF z).integrable_of_hasCompactSupport (.of_compactSpace _)) hA h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing
end
