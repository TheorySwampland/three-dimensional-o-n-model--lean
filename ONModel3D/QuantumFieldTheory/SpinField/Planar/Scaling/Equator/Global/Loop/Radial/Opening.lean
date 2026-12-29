module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Radial.Triangle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Real.Pi.Bounds

/-! Increase the two subangles successively, reflecting the reading
between the two changes. This compares the averages at matched
fractions of their respective openings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Radial

open Real MeasureTheory Set

variable {p : ℝ → ℝ} {L a r c σ : ℝ}

variable {q : ℝ → ℝ} {K d : ℝ}

theorem split_mono (hl : L ∈ Ioc 0 (1/2:ℝ)) (ha : a ∈ Icc 0 L)
    (hp : IntegrableOn p (Icc 0 L)) (hq : IntegrableOn q (Icc 0 L))
    (hr : 0 ≤ r) (hc : c ≤ d) (hm : ∀ x ∈ Icc 0 a, p x ≤ q x) :
    split p r c σ a ≤ split q r d σ a := by
  have hi {f : ℝ → ℝ} (hf : IntegrableOn f (Icc 0 L)) :
      IntervalIntegrable (fun θ => sin (a-θ) * f θ) volume 0 a :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ha.1).mpr
      ((hf.mono_set (Icc_subset_Icc_right ha.2)).continuousOn_mul (by fun_prop) isCompact_Icc)
  have hπ : L ≤ π := hl.2.trans (by linarith only [pi_pos,pi_gt_three])
  have he : bend p a ≤ bend q a := by
    refine intervalIntegral.integral_mono_on ha.1 (hi hp) (hi hq) fun θ hθ => ?_
    exact mul_le_mul_of_nonneg_left (hm θ hθ)
      (sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr hθ.2)
        ((sub_le_self a hθ.1).trans (ha.2.trans hπ)))
  exact sub_le_sub (add_le_add (mul_le_mul_of_nonneg_left he hr)
    (mul_le_mul_of_nonneg_left hc (sin_nonneg_of_nonneg_of_le_pi ha.1 (ha.2.trans hπ)))) le_rfl

variable {f : ℝ → ℝ → ℝ} {B : ℝ}

theorem scaled_le (hl : L ∈ Ioc 0 B) (hk : K ∈ Ioc 0 B) (hlk : L ≤ K)
    (hf : ∀ u ∈ Ioc 0 B, ∀ a ∈ Icc 0 u, f u (u-a) = f u a)
    (hm : ∀ u ∈ Ioc 0 B, ∀ v ∈ Ioc 0 B, u ≤ v → ∀ a ∈ Icc 0 u, f u a ≤ f v a)
    {x : ℝ} (hx : x ∈ Icc 0 1) :
    f L (L*x) ≤ f K (K*x) := by
  let y := L - L*x
  let u := y + K*x
  have hx' : L*x ∈ Icc 0 L := ⟨mul_nonneg hl.1.le hx.1,mul_le_of_le_one_right hl.1.le hx.2⟩
  have hy : y ∈ Icc 0 L := ⟨sub_nonneg.mpr hx'.2,sub_le_self _ hx'.1⟩
  have hl' : L ≤ u := by unfold u y; linarith only [mul_le_mul_of_nonneg_right hlk hx.1]
  have hk' : u ≤ K := by
    unfold u y
    linarith only [mul_le_mul_of_nonneg_right hlk (sub_nonneg.mpr hx.2)]
  have hu : u ∈ Ioc 0 B := ⟨hl.1.trans_le hl',hk'.trans hk.2⟩
  have hv : K*x ∈ Icc 0 u := ⟨mul_nonneg hk.1.le hx.1,le_add_of_nonneg_left hy.1⟩
  rw [← hf L hl _ hx']
  exact (hm _ hl _ hu hl' y hy).trans ((show f u y = f u (K*x) by
    simpa only [show u - K*x = y by unfold u; ring] using hf u hu _ hv).trans_le
      (hm _ hu _ hk hk' _ hv))

theorem fraction_mono (hi : ∀ u ∈ Ioc 0 B, IntervalIntegrable (f u) volume 0 u)
    (hf : ∀ u ∈ Ioc 0 B, ∀ a ∈ Icc 0 u, f u (u-a) = f u a)
    (hm : ∀ u ∈ Ioc 0 B, ∀ v ∈ Ioc 0 B, u ≤ v → ∀ a ∈ Icc 0 u, f u a ≤ f v a) :
    MonotoneOn (fun u => (∫ a in (0:ℝ)..u, f u a) / u) (Ioc 0 B) := by
  have hi' (u : ℝ) (hu : u ∈ Ioc 0 B) :
      IntervalIntegrable (fun x => f u (u*x)) volume 0 1 := by
    simpa only [zero_div,div_self hu.1.ne'] using (hi u hu).comp_mul_left (c := u)
  have he (u : ℝ) (hu : u ∈ Ioc 0 B) :
      (∫ a in (0:ℝ)..u, f u a) / u = ∫ x in (0:ℝ)..1, f u (u*x) := by
    rw [intervalIntegral.integral_comp_mul_left _ hu.1.ne',mul_zero,mul_one,
      smul_eq_mul,div_eq_inv_mul]
  intro u hu v hv huv
  dsimp only
  rw [he u hu,he v hv]
  exact intervalIntegral.integral_mono_on zero_le_one (hi' u hu) (hi' v hv)
    (fun _ hx => scaled_le hu hv huv hf hm hx)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Radial
end
