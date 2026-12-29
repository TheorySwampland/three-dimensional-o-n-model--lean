module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Recovery.Inverse
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Recovery.Cost
import Mathlib.Tactic.Linarith

/-! A signed bound transfers simultaneously to a compact family of
time readings when one common cost covers every pointwise discrepancy. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Recovery

open Filter MeasureTheory Set Real

variable {γ : ℝ} {t : ℕ → ℝ}

private theorem perturb {f g H : ℝ → ℝ} {a b A : ℝ}
    (hl : -A ≤ a) (hab : a ≤ b) (hu : b ≤ A)
    (hf : IntervalIntegrable f volume a b) (hg : IntervalIntegrable g volume a b)
    (hi : IntervalIntegrable H volume (-A) A) (he : ∀ u, |g u-f u| ≤ H u) :
    |∫ u in a..b, g u| ≤ |∫ u in a..b, f u| + (∫ u in -A..A, H u) := by
  have hh : IntervalIntegrable (fun u => |g u-f u|) volume a b := by
    simpa only [Real.norm_eq_abs] using (hg.sub hf).norm
  have hn (u : ℝ) := (abs_nonneg (g u-f u)).trans (he u)
  have hk := intervalIntegral.integral_mono_on hab hh
    (hi.mono_set (by rw [uIcc_of_le hab,uIcc_of_le (hl.trans (hab.trans hu))]; exact Icc_subset_Icc hl hu))
    (fun u _ => he u)
  have hm := hk.trans (intervalIntegral.integral_mono_interval hl hab hu (.of_forall hn) hi)
  have hr := (intervalIntegral.abs_integral_le_integral_abs hab).trans hm
  rw [intervalIntegral.integral_sub hg hf] at hr
  rw [add_comm]
  refine le_trans ?_ (add_le_add hr le_rfl)
  simpa only [sub_zero] using abs_sub_le (∫ u in a..b, g u) (∫ u in a..b, f u) 0

theorem uniform {f : ℕ → ℝ → ℝ} {g : ℕ → ℝ → ℝ → ℝ} {G : ℕ → ℝ → ℝ} {r s : ℝ}
    (hγ : 0 < γ) (hf : Signed t γ f) (hG : Cost t γ G)
    (hi : ∀ᶠ j in atTop, ∀ ρ ∈ Icc r s, ∀ a b, IntervalIntegrable (g j ρ) volume a b)
    (he : ∀ᶠ j in atTop, ∀ ρ ∈ Icc r s, ∀ u, |g j ρ u - f j u| ≤ G j u)
    (hr : ∀ᶠ j in atTop, ∀ a b, IntervalIntegrable (f j) volume a b) :
    ∀ A ≥ (0:ℝ), ∃ C ≥ (0:ℝ), ∀ᶠ j in atTop, ∀ᶠ i in atTop, ∀ ρ ∈ Icc r s,
      ∀ a b, -A ≤ a → a ≤ b → b ≤ A →
        |∫ u in a..b, g j ρ (t i+u)| ≤ C * exp (-(γ/3)*j) := by
  intro A hA
  obtain ⟨B,hB,hb⟩ := hf A hA
  obtain ⟨D,hD,hd⟩ := hG.upper (-A) A (neg_le_self hA)
  refine ⟨B+D,add_nonneg hB hD,?_⟩
  filter_upwards [hb,hd,hG.shifted,hi,he,hr] with j hj hj' hc hi' he' hr'
  have hw : exp (-γ*j) ≤ exp (-(γ/3)*j) :=
    exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith only [hγ]) (Nat.cast_nonneg _))
  filter_upwards [hj,hj'] with i hi₁ hi₂ ρ hρ a b hl hab hu
  have hy : IntervalIntegrable (fun u => f j (t i+u)) volume a b := by
    simpa only [add_sub_cancel_left] using (hr' (t i+a) (t i+b)).comp_add_left (t i)
  have hz : IntervalIntegrable (fun u => g j ρ (t i+u)) volume a b := by
    simpa only [add_sub_cancel_left] using (hi' ρ hρ (t i+a) (t i+b)).comp_add_left (t i)
  rw [add_mul]
  exact (perturb hl hab hu hy hz (hc (t i) (-A) A) (fun u => he' ρ hρ _)).trans
    (add_le_add (hi₁ a b hl hab hu) (hi₂.trans (mul_le_mul_of_nonneg_left hw hD)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Recovery
end
