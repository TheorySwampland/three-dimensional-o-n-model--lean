module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Lattice.Shortage
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Marks.Moment
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction.Box.Result

/-! All one-chain time moments of a rescaled mark are bounded along long records. The near-cell moments use the smoothed time unit, which is comparable to the mark unit at the record itself. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Lattice

open MeasureTheory Filter Set QFTInfra.Foundation Threshold
open Prediction (observedSites mem_observedSites)
open Relative (points Pristine duration duration_pos powers)
open Relative.Probe (frame lifted_points frame_lower)
open Long.Margin (bulk bulk_pos mag_upper ceiling ceiling_pos)
open Long.Profile (Selected)
open Marks (dose powerTime ensemble)
open scoped Topology ENNReal
variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {η M : ℝ} {n L j : ℕ} {a : Point 2 → ℝ}
  {F : Critical.Spacing → SpinConfiguration 2 → Field 2}

section Graph
variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] {g : Graph I E}
  {w V : I → ℝ} {D : Finset I} {c d τ : ℝ}

theorem ensemble_one (g : Graph I E) (w : I → ℝ) {F : (I → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ r, F r ∂ensemble g w 1 = window g w w 1 F := by
  rw [Marks.lintegral_ensemble g w 1 hF]
  change act (mix g w w) (Z g * F) 1 / Z g 1 = _
  rw [mix_read g w w 1 hF,mul_comm,ENNReal.mul_div_cancel_right (Z_pos _ _).ne' (Z_top _ _)]

omit [Fintype E] in
theorem dose_le (hV : V ≤ d • flat D) (hτ : 0 < τ) {r : I → ℝ} (hr : r ≤ 1) :
    dose V 1 r ≤ d*τ * Marked.unitTime D τ r := by
  have h : dose V 1 r ≤ ∑ i, d * (flat D i * (1-r i)) := Finset.sum_le_sum fun i _ => by
    have := mul_le_mul_of_nonneg_right (hV i) (sub_nonneg.mpr (hr i))
    rwa [Pi.smul_apply,smul_eq_mul,mul_assoc] at this
  rw [← Finset.mul_sum,flat_sum] at h
  rw [Marked.unitTime,mul_assoc,mul_div_cancel₀ _ hτ.ne']
  exact h

/-- One chain between windows on D, with marks on D, costs at most the given cell moment. -/
theorem time_window (hw : 0 ≤ w) (hc : 0 ≤ c) (hwc : w ≤ c • flat D) (hV : 0 ≤ V) (hd : 0 ≤ d)
    (hVd : V ≤ d • flat D) (hτ : 0 < τ) (m : ℕ) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ a, ∑ b ∈ D, Marked.total g 1 a b (fun r => ENNReal.ofReal (Marked.unitTime D τ r^m)) ≤
      ENNReal.ofReal (C * ∑ b ∈ D, response g 1 a b)) :
    powerTime g w V 1 m ≤ c^2 * (d*τ)^m * (C * mag g 1 D) := by
  have hf := Marks.ensemble_finite g hw 1
  have hm : Measurable fun r : I → ℝ => ENNReal.ofReal (dose V 1 r^m) :=
    ((Marks.dose_cont V 1).pow m).measurable.ennreal_ofReal
  have hmag := mag_nonneg g 1 D
  have hr : 0 ≤ c^2 * (d*τ)^m * (C * mag g 1 D) := by positivity
  rw [← ENNReal.ofReal_le_ofReal_iff hr,powerTime,ofReal_integral_eq_lintegral_ofReal
    (f := fun r => dose V 1 r^m) (Marks.ensemble_integrable g hw 1 ((Marks.dose_cont V 1).pow m))
    ((Marks.ensemble_bound g w 1).mono fun r hr => pow_nonneg (Marks.dose_nonneg hV hr.2) m),
    ensemble_one g w hm,window]
  have hu (a : I) : ENNReal.ofReal (w a) ≤ ENNReal.ofReal (c * flat D a) := ENNReal.ofReal_le_ofReal (hwc a)
  have ht (a b : I) : Marked.total g 1 a b (fun r => ENNReal.ofReal (dose V 1 r^m)) ≤
      ENNReal.ofReal ((d*τ)^m) * Marked.total g 1 a b (fun r => ENNReal.ofReal (Marked.unitTime D τ r^m)) := by
    have hm' : Measurable fun r : I → ℝ => ENNReal.ofReal (Marked.unitTime D τ r^m) := by
      unfold Marked.unitTime Marked.stay
      fun_prop
    rw [Marked.law_total g 1 a b hm,Marked.law_total g 1 a b hm',← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono_ae ((Marked.law_bound g a b (q := 1) (by exact zero_le_one)).mono fun t ht => ?_)
    rw [← ENNReal.ofReal_mul (by positivity),← mul_pow]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (Marks.dose_nonneg hV ht.2) (dose_le hVd hτ ht.2) m)
  have hflat (f : I → ℝ≥0∞) : ∑ a, ENNReal.ofReal (c * flat D a) * f a = ENNReal.ofReal c * ∑ a ∈ D, f a := by
    classical
    rw [Finset.mul_sum,← Finset.sum_subset (Finset.subset_univ D) fun a _ ha => by
      rw [flat,ite_eq_right ha,mul_zero,ENNReal.ofReal_zero,zero_mul]]
    exact Finset.sum_congr rfl fun a ha => by rw [flat,ite_eq_left ha,mul_one]
  calc _ ≤ ∑ a, ENNReal.ofReal (c * flat D a) * ∑ b, ENNReal.ofReal (c * flat D b) *
        (ENNReal.ofReal ((d*τ)^m) * Marked.total g 1 a b (fun r => ENNReal.ofReal (Marked.unitTime D τ r^m))) :=
      Finset.sum_le_sum fun a _ => mul_le_mul' (hu a) (Finset.sum_le_sum fun b _ => mul_le_mul' (hu b) (ht a b))
    _ ≤ ENNReal.ofReal c * ∑ a ∈ D, (ENNReal.ofReal c * (ENNReal.ofReal ((d*τ)^m) *
        ENNReal.ofReal (C * ∑ b ∈ D, response g 1 a b))) := by
      simp only [hflat]
      refine mul_le_mul_right (Finset.sum_le_sum fun a _ => mul_le_mul_right ?_ _) _
      rw [← Finset.mul_sum]
      exact mul_le_mul_right (h a) _
    _ = _ := by
      have hs (a : I) : 0 ≤ C * ∑ b ∈ D, response g 1 a b :=
        mul_nonneg hC (Finset.sum_nonneg fun b _ => response_nonneg ..)
      have hp : 0 ≤ (d*τ)^m := by positivity
      rw [Finset.sum_congr rfl fun a _ => show _ = ENNReal.ofReal (c*((d*τ)^m*(C*∑ b ∈ D, response g 1 a b))) by
        rw [ENNReal.ofReal_mul hc,ENNReal.ofReal_mul hp],
        ← ENNReal.ofReal_sum_of_nonneg fun a _ => mul_nonneg hc (mul_nonneg hp (hs a)),← ENNReal.ofReal_mul hc]
      congr 1
      simp only [← Finset.mul_sum]
      rw [mag]
      simp only [row]
      ring
end Graph

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Lattice
end
