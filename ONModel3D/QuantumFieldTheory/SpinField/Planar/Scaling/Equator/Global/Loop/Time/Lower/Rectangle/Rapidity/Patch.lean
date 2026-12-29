module

public import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A weighted maximum-modulus bound for functions locally approximated
by holomorphic charts on overlapping disks. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Sharp.Rapidity

open Set Metric Complex
open scoped ComplexConjugate

private noncomputable def tilt (z w : ℂ) : ℂ :=
  Complex.exp (2 * conj z * w - ((‖z‖ ^ 2 : ℝ) : ℂ))

private theorem tilt_norm (z w : ℂ) :
    ‖tilt z w‖ = Real.exp (‖w‖ ^ 2 - dist w z ^ 2) := by
  rw [tilt, Complex.norm_exp, dist_eq_norm]
  congr 1
  have h₂re : (2 : ℂ).re = 2 := Complex.natCast_re 2
  have h₂im : (2 : ℂ).im = 0 := Complex.natCast_im 2
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
    h₂re, h₂im]
  ring

private theorem tilt_entire (z : ℂ) : Differentiable ℂ (tilt z) :=
  Complex.differentiable_exp.comp
    ((differentiable_id.const_mul (2 * conj z)).sub_const ((‖z‖ ^ 2 : ℝ) : ℂ))

private theorem center_bound {F f : ℂ → ℂ} {z : ℂ} {ρ b W M : ℝ}
    (hρ : 0 < ρ) (hb : 0 ≤ b) (hW : 0 ≤ W)
    (hf : DifferentiableOn ℂ f (ball z (2 * ρ)))
    (he : ∀ w ∈ closedBall z ρ, ‖F w - f w‖ ≤ b)
    (hw : ∀ w ∈ closedBall z ρ, Real.exp (‖w‖ ^ 2) ≤ W)
    (hm : ∀ w ∈ closedBall z ρ, ‖F w‖ * Real.exp (‖w‖ ^ 2) ≤ M) :
    ‖F z‖ * Real.exp (‖z‖ ^ 2) ≤ Real.exp (-(ρ ^ 2)) * M + 2 * b * W := by
  let g (w : ℂ) := f w * tilt z w
  let q := Real.exp (-(ρ ^ 2))
  have hq : 0 ≤ q := (Real.exp_pos _).le
  have hq1 : q ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg ρ))
  have hg : DifferentiableOn ℂ g (ball z (2 * ρ)) := hf.mul (tilt_entire z).differentiableOn
  have hbdy (w : ℂ) (hw' : w ∈ frontier (ball z ρ)) : ‖g w‖ ≤ q * M + b * W := by
    have hd := mem_sphere.mp (frontier_ball_subset_sphere hw')
    have hcl : w ∈ closedBall z ρ := mem_closedBall.mpr hd.le
    have he' : ‖f w‖ ≤ ‖F w‖ + b := by
      have h := norm_sub_norm_le (f w) (F w)
      rw [norm_sub_rev] at h
      linarith only [h, he w hcl]
    calc
      ‖g w‖ = q * (‖f w‖ * Real.exp (‖w‖ ^ 2)) := by
        simp only [g, q, norm_mul, tilt_norm, hd, sub_eq_add_neg, Real.exp_add]
        ring
      _ ≤ q * ((‖F w‖ + b) * Real.exp (‖w‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right he' (Real.exp_pos _).le) hq
      _ ≤ q * (M + b * W) := by
        rw [add_mul]
        exact mul_le_mul_of_nonneg_left (add_le_add (hm w hcl)
          (mul_le_mul_of_nonneg_left (hw w hcl) hb)) hq
      _ ≤ q * M + b * W := by
        rw [mul_add]
        exact add_le_add le_rfl (mul_le_of_le_one_left (mul_nonneg hb hW) hq1)
  have hmax := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
    (hg.diffContOnCl_ball (closedBall_subset_ball (by linarith only [hρ]))) hbdy
    (subset_closure (mem_ball_self hρ))
  have hz : z ∈ closedBall z ρ := mem_closedBall_self hρ.le
  have hFz : ‖F z‖ ≤ ‖f z‖ + b := by linarith only [norm_sub_norm_le (F z) (f z), he z hz]
  calc
    _ ≤ (‖f z‖ + b) * Real.exp (‖z‖ ^ 2) :=
      mul_le_mul_of_nonneg_right hFz (Real.exp_pos _).le
    _ = ‖g z‖ + b * Real.exp (‖z‖ ^ 2) := by
      simp [g, tilt_norm, add_mul]
    _ ≤ (q * M + b * W) + b * W :=
      add_le_add hmax (mul_le_mul_of_nonneg_left (hw z hz) hb)
    _ = _ := by dsimp only [q]; ring

theorem patch_bound {r L ρ a b : ℝ} {F : ℂ → ℂ}
    (hr : 0 < r) (hrL : r < L) (hρ : 0 < ρ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hpatch : ∀ z : ℂ, r < ‖z‖ → ‖z‖ < L → ∃ f : ℂ → ℂ,
      DifferentiableOn ℂ f (ball z (2 * ρ)) ∧ ∀ w ∈ closedBall z ρ, ‖F w - f w‖ ≤ b)
    (hboundary : ∀ z : ℂ, ‖z‖ ≤ L + ρ → (‖z‖ ≤ r ∨ L ≤ ‖z‖) → ‖F z‖ ≤ a)
    (hF : ∃ B : ℝ, ∀ z : ℂ, ‖z‖ ≤ L + ρ → ‖F z‖ ≤ B) :
    let C := 2 * Real.exp ((L + ρ) ^ 2) / (1 - Real.exp (-(ρ ^ 2)))
    0 < C ∧ ∀ z : ℂ, ‖z‖ ≤ L → ‖F z‖ ≤ C * (a + b) := by
  let W := Real.exp ((L + ρ) ^ 2)
  let q := Real.exp (-(ρ ^ 2))
  let S := (fun z : ℂ => ‖F z‖ * Real.exp (‖z‖ ^ 2)) '' {z : ℂ | ‖z‖ ≤ L + ρ}
  let M := sSup S
  have hW : 0 < W := Real.exp_pos _
  have hden : 0 < 1 - q :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (pow_pos hρ 2)))
  have hweight (z : ℂ) (hz : ‖z‖ ≤ L + ρ) : Real.exp (‖z‖ ^ 2) ≤ W :=
    Real.exp_le_exp.mpr (pow_le_pow_left₀ (norm_nonneg _) hz 2)
  have hmem (z : ℂ) (hz : ‖z‖ ≤ L + ρ) : ‖F z‖ * Real.exp (‖z‖ ^ 2) ∈ S := ⟨z, hz, rfl⟩
  have hzero : ‖(0 : ℂ)‖ ≤ L + ρ := by
    simpa only [norm_zero] using add_nonneg (hr.trans hrL).le hρ.le
  have hS : S.Nonempty := ⟨_, hmem 0 hzero⟩
  have hSbdd : BddAbove S := by
    obtain ⟨B, hB⟩ := hF
    refine ⟨max B 0 * W, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    exact mul_le_mul ((hB z hz).trans (le_max_left _ _)) (hweight z hz)
      (Real.exp_pos _).le (le_max_right _ _)
  have hM (z : ℂ) (hz : ‖z‖ ≤ L + ρ) : ‖F z‖ * Real.exp (‖z‖ ^ 2) ≤ M :=
    le_csSup hSbdd (hmem z hz)
  have hM₀ : 0 ≤ M := (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le).trans (hM 0 hzero)
  have hstep : M ≤ q * M + (a + 2 * b) * W := by
    apply csSup_le hS
    rintro _ ⟨z, hz, rfl⟩
    by_cases houter : ‖z‖ ≤ r ∨ L ≤ ‖z‖
    · calc
        ‖F z‖ * Real.exp (‖z‖ ^ 2) ≤ a * W :=
          mul_le_mul (hboundary z hz houter) (hweight z hz) (Real.exp_pos _).le ha
        _ ≤ _ := by
          have hq : 0 ≤ q := (Real.exp_pos _).le
          nlinarith only [mul_nonneg hq hM₀, mul_nonneg hb hW.le]
    · have hzr : r < ‖z‖ := lt_of_not_ge (fun hz' => houter (.inl hz'))
      have hzL : ‖z‖ < L := lt_of_not_ge (fun hz' => houter (.inr hz'))
      obtain ⟨f, hf, he⟩ := hpatch z hzr hzL
      have hball (w : ℂ) (hw : w ∈ closedBall z ρ) : ‖w‖ ≤ L + ρ := by
        have hd := mem_closedBall.mp hw
        rw [dist_eq_norm] at hd
        have ht := norm_add_le (w - z) z
        rw [sub_add_cancel] at ht
        linarith only [ht, hd, hzL]
      calc
        ‖F z‖ * Real.exp (‖z‖ ^ 2) ≤ q * M + 2 * b * W :=
          center_bound hρ hb hW.le hf he
            (fun w hw => hweight w (hball w hw)) (fun w hw => hM w (hball w hw))
        _ ≤ _ := by nlinarith only [mul_nonneg ha hW.le]
  have hbound : M ≤ (2 * W / (1 - q)) * (a + b) := calc
    M ≤ ((a + 2 * b) * W) / (1 - q) := (le_div_iff₀ hden).mpr (by nlinarith only [hstep])
    _ ≤ (2 * (a + b) * W) / (1 - q) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith only [ha]) hW.le) hden.le
    _ = _ := by ring
  change 0 < 2 * W / (1 - q) ∧ _
  refine ⟨div_pos (mul_pos zero_lt_two hW) hden, ?_⟩
  intro z hz
  refine (le_mul_of_one_le_right (norm_nonneg _) (Real.one_le_exp (sq_nonneg ‖z‖))).trans ?_
  exact (hM z (hz.trans (le_add_of_nonneg_right hρ.le))).trans hbound

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Sharp.Rapidity
end
