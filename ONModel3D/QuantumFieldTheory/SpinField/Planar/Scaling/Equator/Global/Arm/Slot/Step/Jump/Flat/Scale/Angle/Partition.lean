module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Erase.Bound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! For each angle in a dyadic subinterval freeze the second parameter
at the right endpoint. Integral bounds on the subintervals telescope,
and right continuity recovers the diagonal. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Scale.Angle

open MeasureTheory Filter Real Set
open scoped Topology ComplexConjugate
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open TwoSided Shoulder.Corner

variable {a b x p q C : ℝ} {f : ℝ → ℝ → ℝ} {w : ℝ → ℝ}

private def sample : ℕ → ℝ → ℝ → ℝ → ℝ
  | 0, _, q, _ => q
  | n+1, p, q, x =>
    if x < (p+q)/2 then sample n p ((p+q)/2) x else sample n ((p+q)/2) q x

private theorem sample_dist (n : ℕ) (h : x ∈ Icc p q) :
    x ≤ sample n p q x ∧ sample n p q x ≤ x + (q-p) * (1/2)^n := by
  induction n generalizing p q with
  | zero =>
    rw [sample,pow_zero,mul_one]
    exact ⟨h.2,by linarith only [h.1]⟩
  | succ n ih =>
    rw [sample,pow_succ]
    split
    · next hx =>
      rw [show (q-p) * ((1/2)^n * (1/2)) = ((p+q)/2-p) * (1/2)^n by ring]
      exact ih ⟨h.1,hx.le⟩
    next hx =>
      rw [show (q-p) * ((1/2)^n * (1/2)) = (q-(p+q)/2) * (1/2)^n by ring]
      exact ih ⟨le_of_not_gt hx,h.2⟩

private theorem sample_limit (h : x ∈ Icc p q) :
    Tendsto (fun n => sample n p q x) atTop (𝓝[≥] x) := by
  have hv := tendsto_pow_atTop_nhds_zero_of_lt_one (show 0 ≤ (1/2:ℝ) by norm_num)
    (by norm_num)
  have hu : Tendsto (fun n : ℕ => x+(q-p)*(1/2)^n) atTop (𝓝 x) := by
    simpa only [mul_zero,add_zero] using (tendsto_const_nhds (x := x)).add (hv.const_mul (q-p))
  exact tendsto_nhdsWithin_iff.mpr
    ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
      (fun n => (sample_dist n h).1) (fun n => (sample_dist n h).2),
      Eventually.of_forall fun n => (sample_dist n h).1⟩

private theorem sample_measurable (hm : ∀ s, Measurable (f s)) (n : ℕ) (p q : ℝ) :
    Measurable (fun x => f (sample n p q x) x) := by
  induction n generalizing p q with
  | zero => exact hm q
  | succ n ih =>
    have he (x : ℝ) : f (sample (n+1) p q x) x = if x < (p+q)/2 then
        f (sample n p ((p+q)/2) x) x else f (sample n ((p+q)/2) q x) x := by
      rw [sample]
      split <;> rfl
    simp_rw [he]
    exact Measurable.ite measurableSet_Iio (ih _ _) (ih _ _)

private theorem sample_bound (hm : ∀ s, Measurable (f s)) (hu : ∀ s x, |f s x| ≤ C)
    (hpay : ∀ p q, a ≤ p → p ≤ q → q ≤ b →
      (∫ x in Ioo p q, f q x) ≤ w q - w p)
    (n : ℕ) (hp : a ≤ p) (hpq : p ≤ q) (hq : q ≤ b) :
    (∫ x in Ioo p q, f (sample n p q x) x) ≤ w q - w p := by
  induction n generalizing p q with
  | zero => exact hpay p q hp hpq hq
  | succ n ih =>
    let c := (p+q)/2
    have h₁ : p ≤ c := by unfold c; linarith only [hpq]
    have h₂ : c ≤ q := by unfold c; linarith only [hpq]
    have hi : IntegrableOn (fun x => f (sample (n+1) p q x) x) (Ioo p q) := by
      refine (integrableOn_const (C := C) measure_Ioo_lt_top.ne).mono'
        (sample_measurable hm _ _ _).aestronglyMeasurable ?_
      exact Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hu _ _
    have hl : EqOn (fun x => f (sample (n+1) p q x) x)
        (fun x => f (sample n p c x) x) (Ioo p c) := fun x hx => by
      change f (sample (n+1) p q x) x = f (sample n p c x) x
      rw [sample,ite_eq_left hx.2]
    have hr : EqOn (fun x => f (sample (n+1) p q x) x)
        (fun x => f (sample n c q x) x) (Ioo c q) := fun x hx => by
      change f (sample (n+1) p q x) x = f (sample n c q x) x
      rw [sample,ite_eq_right hx.1.not_gt]
    rw [← Erase.split h₁ h₂ hi,setIntegral_congr_fun measurableSet_Ioo hl,
      setIntegral_congr_fun measurableSet_Ioo hr]
    exact (add_le_add (ih hp h₁ (h₂.trans hq)) (ih (hp.trans h₁) h₂ hq)).trans
      (by linarith only)

theorem diagonal (hab : a ≤ b) (hm : ∀ s, Measurable (f s)) (hu : ∀ s x, |f s x| ≤ C)
    (ht : ∀ x ∈ Ioo a b, Tendsto (fun s => f s x) (𝓝[≥] x) (𝓝 (f x x)))
    (hpay : ∀ p q, a ≤ p → p ≤ q → q ≤ b →
      (∫ x in Ioo p q, f q x) ≤ w q - w p) :
    (∫ x in Ioo a b, f x x) ≤ w b - w a := by
  have hlim : Tendsto (fun n => ∫ x in Ioo a b, f (sample n a b x) x) atTop
      (𝓝 (∫ x in Ioo a b, f x x)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => C)
      (fun n => (sample_measurable hm n a b).aestronglyMeasurable)
      (integrableOn_const measure_Ioo_lt_top.ne) ?_ ?_
    · exact fun _ => Eventually.of_forall fun _ => by rw [Real.norm_eq_abs]; exact hu _ _
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact (ht x hx).comp (sample_limit (Ioo_subset_Icc_self hx))
  exact le_of_tendsto hlim (Eventually.of_forall fun n => sample_bound hm hu hpay n le_rfl hab le_rfl)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Scale.Angle
end
