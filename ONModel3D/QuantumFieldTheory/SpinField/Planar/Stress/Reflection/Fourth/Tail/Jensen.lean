module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Fourth.Tail.Factor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Hole.Concavity
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Hole.Factor
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Hole.Concavity
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Twist.Jensen
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Twist.Derivative
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # The antipodal cost from finite Jensen products -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Tail

open Construction Construction.WallGate
open WallGate.Angle WallGate.Hole Filter Function MeromorphicOn Metric Real Set
open scoped ComplexConjugate Topology

variable {R x y K : ℝ} {f : ℂ → ℂ}

private def shift (f : ℂ → ℂ) (R x : ℝ) := correction f R x - correction f R 0

private theorem finite_loss (hf : AnalyticOnNhd ℂ f Set.univ)
    (hl : ZerosBeyond f) (hR : 2 ≤ R) (hx : x ∈ Ico (0 : ℝ) 1)
    (hy : y ∈ Ico (0 : ℝ) 1) :
    y * ((1 - R⁻¹) * loss (shift f R x)) ≤ x * shift f R y := by
  classical
  have hbl := hf.mono (subset_univ (ball (0 : ℂ) R))
  have hcl := hf.mono (subset_univ (closedBall (0 : ℂ) R))
  let d := divisor f (ball 0 R)
  have hd := hcl.meromorphicOn.divisor_ball_support_finite
  let S := hd.toFinset
  have he (w : ℂ) : correction f R w =
      ∑ i ∈ S, (d i : ℝ) * log ‖Complex.canonicalFactor R i w‖ := by
    refine finsum_eq_sum_of_support_subset _ ?_
    intro z hz
    refine hd.mem_toFinset.mpr ?_
    intro he
    apply hz
    simp [show divisor f (ball 0 R) z = 0 from he]
  have hs (w : ℝ) : shift f R w = ∑ i ∈ S, (d i : ℝ) * factor R i w := by
    simp only [shift, he, factor, mul_sub, Finset.sum_sub_distrib]
  have hz (z : ℂ) (hz : z ∈ S) : ∃ a : ℝ, 1 ≤ a ∧ a < R ∧ z = a := by
    have hzd : d z ≠ 0 := hd.mem_toFinset.mp hz
    have hzm := d.supportWithinDomain hzd
    have hzf : f z = 0 := by
      by_contra hn
      apply hzd
      change divisor f _ z = 0
      rw [hbl.meromorphicOn.divisor_apply hzm,
        (hbl _ hzm).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr hn]
      simp
    obtain ⟨a, ha, rfl⟩ := hl z hzf
    have ha' : 0 ≤ a := zero_le_one.trans ha
    have hR : a < R := by simpa [mem_ball, abs_of_nonneg ha'] using hzm
    exact ⟨a, ha, hR, rfl⟩
  have hp (z : ℂ) (_ : z ∈ S) : 0 ≤ d z := MeromorphicOn.AnalyticOnNhd.divisor_nonneg hbl _
  have hg (z : ℂ) (h : z ∈ S) : 0 ≤ factor R z x := by
    obtain ⟨a, ha, ha', rfl⟩ := hz z h
    have hu : 0 < R ^ 2 - a ^ 2 := sub_pos.mpr (sq_lt_sq' (by linarith) ha')
    exact le_trans (mul_nonneg (div_nonneg hu.le (mul_nonneg (sq_nonneg _) (zero_le_one.trans ha))) hx.1)
      (factor_lower ha ha' hx)
  have h₁ : 0 ≤ 1 - R⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ (by linarith))
  rw [hs, hs]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (loss_sum hp hg) h₁) hy.1).trans ?_
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun z h => ?_
  obtain ⟨a, ha, ha', rfl⟩ := hz z h
  rw [mul_left_comm (1 - R⁻¹), mul_left_comm y, mul_left_comm x]
  refine mul_le_mul_of_nonneg_left ?_ (by exact_mod_cast hp _ h)
  exact (mul_le_mul_of_nonneg_left (factor_price ha ha' hx) hy.1).trans
    ((show y * ((R ^ 2 - a ^ 2) / (R ^ 2 * a) * x) = x * ((R ^ 2 - a ^ 2) / (R ^ 2 * a) * y) by ring).trans_le
      (mul_le_mul_of_nonneg_left (factor_lower ha ha' hy) hx.1))

private theorem shift_limit (hf : AnalyticOnNhd ℂ f Set.univ)
    (hl : ZerosBeyond f) (hg : Growth f) (hx : x ∈ Ico (0 : ℝ) 1) :
    Tendsto (fun u : ℝ => shift f (u ^ 2) x) atTop (𝓝 (log ‖f 0‖ - log ‖f x‖)) := by
  have h0 := converge hf hl hg (show (0 : ℝ) ∈ Ico 0 1 from ⟨le_rfl, zero_lt_one⟩)
  simpa only [Complex.ofReal_zero, sub_sub_sub_cancel_left, shift] using
    h0.sub (converge hf hl hg hx)

private theorem loss_limit (hf : AnalyticOnNhd ℂ f Set.univ)
    (hl : ZerosBeyond f) (hg : Growth f) (hx : x ∈ Ico (0 : ℝ) 1)
    (hy : y ∈ Ico (0 : ℝ) 1) :
    y * (1 - ‖f x / f 0‖) ≤ x * (log ‖f 0‖ - log ‖f y‖) := by
  have hp : Tendsto (fun u : ℝ => 1 - (u ^ 2)⁻¹) atTop (𝓝 1) := by
    simpa only [inv_pow, zero_pow (by decide : 2 ≠ 0), sub_zero] using
      ((tendsto_inv_atTop_zero (𝕜 := ℝ)).pow 2).const_sub 1
  have ht := ((shift_limit hf hl hg hx).neg.rexp).const_sub 1
  have hn : f 0 ≠ 0 := by simpa using hl.ne zero_lt_one
  rw [neg_sub, ← log_div (norm_ne_zero_iff.mpr (hl.ne hx.2)) (norm_ne_zero_iff.mpr hn),
    exp_log (div_pos (norm_pos_iff.mpr (hl.ne hx.2)) (norm_pos_iff.mpr hn)), ← norm_div] at ht
  have hh := (hp.mul ht).const_mul y
  rw [one_mul] at hh
  refine le_of_tendsto_of_tendsto hh ((shift_limit hf hl hg hy).const_mul x) ?_
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with u hu
  exact finite_loss hf hl (by nlinarith only [hu] : 2 ≤ u ^ 2) hx hy

theorem loss_le_slope (hf : AnalyticOnNhd ℂ f Set.univ)
    (hl : ZerosBeyond f) (hg : Growth f) (hK : deriv f 0 = -(K : ℂ) * f 0)
    (hx : x ∈ Ico (0 : ℝ) 1) : 1 - ‖f x / f 0‖ ≤ x * K := by
  have h₀ : f 0 ≠ 0 := by simpa using hl.ne zero_lt_one
  have ht := ((log_deriv hf h₀ hK).tendsto_slope_zero_right.neg).const_mul x
  rw [neg_neg] at ht
  apply ge_of_tendsto ht
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with y hy
  have hh := loss_limit hf hl hg hx ⟨hy.1.le, hy.2⟩
  simp only [smul_eq_mul, zero_add, Complex.ofReal_zero, div_self h₀, norm_one, log_one,
    sub_zero, norm_div, log_div (norm_ne_zero_iff.mpr (hl.ne hy.2)) (norm_ne_zero_iff.mpr h₀)]
  have hp := hy.1
  rw [norm_div] at hh
  field_simp at hh ⊢
  linarith only [hh]

private theorem endpoint (hf : AnalyticOnNhd ℂ f Set.univ)
    (hl : ZerosBeyond f) (hg : Growth f) (hK : deriv f 0 = -(K : ℂ) * f 0) :
    1 - ‖f 1 / f 0‖ ≤ K := by
  have ht : Tendsto (fun x : ℝ => x) (𝓝[<] 1) (𝓝 1) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have h := (((hf _ (mem_univ _)).continuousAt.tendsto.comp
    (Complex.continuous_ofReal.continuousAt.tendsto.comp ht)).div_const (f 0)).norm.const_sub 1
  have he := ht.mul_const K
  rw [one_mul] at he
  rw [Complex.ofReal_one] at h
  refine le_of_tendsto_of_tendsto h he ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with x hx
  exact loss_le_slope hf hl hg hK ⟨hx.1.le, hx.2⟩

theorem antipode (hf : AnalyticOnNhd ℂ f Set.univ)
    (hl : Located f) (hg : Growth f) (hK : deriv f 0 = -(K : ℂ) * f 0) :
    ‖f 0‖ - ‖f 2‖ ≤ 2 * K * ‖f 0‖ := by
  let g := fun z : ℂ => f (2 * z)
  have ha : AnalyticOnNhd ℂ g Set.univ := fun z _ =>
    (hf (2 * z) (mem_univ _)).fun_comp (f := fun z : ℂ => 2 * z)
      (analyticAt_const.mul analyticAt_id)
  have hd : deriv g 0 = -((2 * K : ℝ) : ℂ) * g 0 := by
    have h₁ := ((hf (2 * 0) (mem_univ _)).differentiableAt.hasDerivAt).scomp 0
      ((hasDerivAt_id' (0 : ℂ)).const_mul 2)
    change HasDerivAt g _ _ at h₁
    rw [h₁.deriv]
    simp only [g, mul_zero, hK, smul_eq_mul, mul_one, Complex.ofReal_mul, Complex.ofReal_ofNat]
    ring
  have he := endpoint ha (scaled_zeros hl) (scaled_growth hg) hd
  simp only [g, mul_zero, mul_one, norm_div] at he
  have h0 : f 0 ≠ 0 := by simpa using hl.ne zero_le_one
  have hv := mul_le_mul_of_nonneg_right he (norm_nonneg (f 0))
  rwa [sub_mul, one_mul, div_mul_cancel₀ _ (norm_ne_zero_iff.mpr h0)] at hv

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Tail
end
