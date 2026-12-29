module

public import UniqueCFT.Selection.Loop.Shift
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! # The price of a logarithmic measurement window

Transport the time average back from each displacement before
integrating across the window. The same computation bounds a dyadic
average charged to a finite list of displaced observations. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time

open UniqueCFT.Selection UniqueCFT.Selection.Loop Filter Real Set MeasureTheory
open scoped Topology

variable {α A t a b K : ℝ} {Y V : ℝ → ℝ} {ι : Type*}

/-- Return to the center from every point of the averaging interval. -/
theorem window_lower (hα : 0 < α) (h : Weighted α Y t) (hm : Measurable Y)
    (hp : ∀ s, 0 ≤ Y s) (hab : a ≤ b) (ha : -A ≤ a) (hb : b ≤ A) :
    (b-a) * exp (-α*A) * smooth α Y t ≤ smooth α (fun u => ∫ z in a..b, Y (u+z)) t := by
  have hi := h.local_joint hα hm hp ha hb
  have he := integral_integral_swap (f := fun v z => timeKernel α v * Y (t+v+z)) hi
  simp only [integral_const_mul] at he
  unfold smooth
  simp only [intervalIntegral.integral_of_le hab]
  rw [he]
  have ht := integral_mono_ae (integrable_const (exp (-α*A) * smooth α Y t))
    hi.integral_prod_right (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
      have hz' : |-z| ≤ A := by
        rw [abs_neg]
        exact abs_le.mpr ⟨ha.trans hz.1.le,hz.2.trans hb⟩
      have hv := (h.shift hα hm z).shift_le hα hm hp hz'
      rw [add_neg_cancel_right] at hv
      rw [neg_mul,exp_neg,← div_eq_inv_mul,div_le_iff₀ (exp_pos _),mul_comm]
      simpa only [smooth,add_right_comm t z] using hv)
  rw [setIntegral_const, Real.volume_real_Ioc,max_eq_left (sub_nonneg.mpr hab),smul_eq_mul,
    ← mul_assoc] at ht
  exact ht

private theorem weighted_budget (hα : 0 < α) (h : Weighted α V t) (hm : Measurable V)
    (hp : ∀ s, 0 ≤ V s) (s : Finset ι) (c u : ι → ℝ) (hc : ∀ j ∈ s, 0 ≤ c j) (K : ℝ) :
    Weighted α (fun x => K + ∑ j ∈ s, c j * V (x+u j)) t ∧
      smooth α (fun x => K + ∑ j ∈ s, c j * V (x+u j)) t ≤
        K + ∑ j ∈ s, c j * exp (α * |u j|) * smooth α V t := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty,add_zero]
    refine ⟨(kernel_integrable hα).mul_const K,?_⟩
    rw [smooth,integral_mul_const,kernel_mass hα,one_mul]
  | @insert j s hj ih =>
    obtain ⟨hi,hl⟩ := ih fun k hk => hc k (Finset.mem_insert_of_mem hk)
    have hj' : Weighted α (fun x => c j * V (x+u j)) t := by
      unfold Weighted
      simp_rw [mul_left_comm (timeKernel α _) (c j)]
      simpa only [add_right_comm t (u j)] using
        Integrable.const_mul (h.shift hα hm (u j)) (c j)
    simp only [Finset.sum_insert hj,← add_assoc]
    rw [show (fun x => K + c j * V (x+u j) + ∑ i ∈ s, c i * V (x+u i)) =
        (fun x => c j * V (x+u j) + (K + ∑ i ∈ s, c i * V (x+u i))) from
        funext fun _ => by rw [add_comm K,add_assoc],
      add_comm K,add_assoc]
    have hw : Weighted α (fun x => c j * V (x+u j) + (K + ∑ i ∈ s, c i * V (x+u i))) t := by
      simpa only [Weighted,Pi.add_def,mul_add] using Integrable.add hj' hi
    refine ⟨hw,?_⟩
    unfold smooth
    simp only [mul_add (timeKernel α _) (c j * _) (K + _)]
    rw [integral_add hj' hi]
    refine add_le_add ?_ hl
    simp_rw [mul_left_comm (timeKernel α _) (c j)]
    rw [integral_const_mul,mul_assoc]
    simpa only [smooth,add_right_comm t (u j)] using
      mul_le_mul_of_nonneg_left (h.shift_le hα hm hp (le_rfl (a := |u j|)))
        (hc _ (Finset.mem_insert_self ..))

/-- The exact cost of a dyadic comparison on all translated windows. -/
theorem window_transfer (hα : 0 < α)
    (hY : Weighted α Y t) (hm : Measurable Y) (hp : ∀ s, 0 ≤ Y s)
    (hV : Weighted α V t) (hmV : Measurable V) (hpV : ∀ s, 0 ≤ V s)
    (s : Finset ι) (c u : ι → ℝ) (hc : ∀ j ∈ s, 0 ≤ c j) (_hK : 0 ≤ K)
    (hw : ∀ x : ℝ, (∫ z in Icc x (x+log 2), Y z) ≤
      K + ∑ j ∈ s, c j * V (x+u j)) :
    smooth α Y t ≤ (exp (α * log 2) / log 2) *
      (K + ∑ j ∈ s, c j * exp (α * |u j|) * smooth α V t) := by
  have hd : 0 < log 2 := log_pos one_lt_two
  obtain ⟨hi,hh⟩ := weighted_budget hα hV hmV hpV s c u hc K
  obtain ⟨hh',_⟩ := hY.window hα hm hp hd.le (neg_nonpos.mpr hd.le) le_rfl
  have hl := window_lower hα hY hm hp hd.le (neg_nonpos.mpr hd.le) le_rfl
  rw [sub_zero,neg_mul,exp_neg] at hl
  have hv := hl.trans ((integral_mono hh' hi (by
    intro v
    refine mul_le_mul_of_nonneg_left ?_ (timeKernel_nonneg hα v)
    dsimp only
    rw [intervalIntegral.integral_comp_add_left,add_zero,intervalIntegral.integral_of_le
      (le_add_of_nonneg_right hd.le),← integral_Icc_eq_integral_Ioc]
    exact hw _)).trans hh)
  have h₁ := mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ exp (α * log 2) / log 2)
  refine le_trans ?_ h₁
  rw [← mul_assoc,← mul_assoc]
  exact le_of_eq (by field_simp)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time
