module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Smear
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The average of an operator with a smooth weight of compact support moves
smoothly in the operator norm. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial

open Filter MeasureTheory UniqueCFT.Geometry.Wedge
open scoped Topology ContDiff

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {U : ℝ → Motion H} {N : VonNeumannAlgebra H} {X : H →L[ℂ] H} {g : ℝ → ℝ}

private theorem shift_continuous (hg : Continuous g) (s : ℝ) : Continuous fun t => g (t - s) :=
  hg.comp (continuous_sub_right s)

private theorem shift_compact (hc : HasCompactSupport g) (s : ℝ) :
    HasCompactSupport fun t => g (t - s) :=
  hc.comp_homeomorph (Homeomorph.subRight s)

/-- The first order error of a shift, in the mean. -/
private theorem remainder (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) :
    ∃ C, 0 ≤ C ∧ ∀ s e : ℝ, |e| ≤ 1 →
      (∫ t, |(g (t - (s + e)) + (-1) * g (t - s)) + e * deriv g (t - s)|) ≤ C * e^2 := by
  have hg₁ : ContDiff ℝ ∞ (deriv g) := (contDiff_infty_iff_deriv.mp hg).2
  have hg₂ : ContDiff ℝ ∞ (deriv (deriv g)) := (contDiff_infty_iff_deriv.mp hg₁).2
  obtain ⟨K,hK⟩ := hc.deriv.deriv.exists_bound_of_continuous hg₂.continuous
  have hK₀ : 0 ≤ K := (norm_nonneg _).trans (hK 0)
  obtain ⟨R,hR,hr⟩ := hc.isCompact.isBounded.subset_closedBall_lt 0 0
  have hout {u : ℝ} (hu : R < |u|) : g u = 0 := by
    by_contra hn
    have := hr (subset_tsupport g hn)
    rw [Metric.mem_closedBall,Real.dist_eq,sub_zero] at this
    exact this.not_gt hu
  have hout' {u : ℝ} (hu : R < |u|) : deriv g u = 0 := by
    by_contra hn
    have := hr (tsupport_deriv_subset (subset_tsupport _ hn))
    rw [Metric.mem_closedBall,Real.dist_eq,sub_zero] at this
    exact this.not_gt hu
  have hd (u : ℝ) : HasDerivAt g (deriv g u) u := (hg.differentiable (by simp) u).hasDerivAt
  have hd' (u v : ℝ) : |deriv g u - deriv g v| ≤ K * |u - v| := by
    have h := Convex.norm_image_sub_le_of_norm_deriv_le (f := deriv g) (s := Set.univ)
      (fun x _ => hg₁.differentiable (by simp) x) (fun x _ => hK x) convex_univ
      (Set.mem_univ v) (Set.mem_univ u)
    exact h
  have hp (u e : ℝ) : |(g (u - e) + (-1) * g u) + e * deriv g u| ≤ K * e^2 := by
    let φ (r : ℝ) := g (u - r) + r * deriv g u
    have hφ (r : ℝ) : HasDerivAt φ (-deriv g (u - r) + deriv g u) r := by
      have h₁ := (hd (u - r)).comp_const_sub u r
      have h₂ := (hasDerivAt_id' r).mul_const (deriv g u)
      rw [one_mul] at h₂
      exact h₁.add h₂
    have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := φ)
      (s := Metric.closedBall 0 |e|) (C := K * |e|)
      (fun r _ => (hφ r).hasDerivWithinAt) (fun r hr => ?_) (convex_closedBall _ _)
      (Metric.mem_closedBall_self (abs_nonneg e))
      (show e ∈ Metric.closedBall (0:ℝ) |e| by rw [Metric.mem_closedBall,Real.dist_eq,sub_zero])
    · have he : φ e - φ 0 = (g (u - e) + (-1) * g u) + e * deriv g u := by
        simp only [φ,sub_zero,zero_mul,add_zero]
        ring
      rw [he,sub_zero,Real.norm_eq_abs,Real.norm_eq_abs,mul_assoc,← pow_two,sq_abs] at h
      exact h
    · rw [Metric.mem_closedBall,Real.dist_eq,sub_zero] at hr
      rw [neg_add_eq_sub,Real.norm_eq_abs]
      refine (hd' u (u - r)).trans ?_
      rw [sub_sub_cancel]
      exact mul_le_mul_of_nonneg_left hr hK₀
  refine ⟨K * (2*(R+1)),by positivity,fun s e he => ?_⟩
  have hshift := integral_sub_right_eq_self
    (fun u => |(g (u - e) + (-1) * g u) + e * deriv g u|) (μ := volume) s
  have hform : (fun t => |(g (t - (s + e)) + (-1) * g (t - s)) + e * deriv g (t - s)|) =
      fun t => |(g ((t - s) - e) + (-1) * g (t - s)) + e * deriv g (t - s)| := by
    funext t
    rw [sub_sub]
  rw [hform,hshift]
  have hle (u : ℝ) : |(g (u - e) + (-1) * g u) + e * deriv g u| ≤
      (Set.Icc (-(R+1)) (R+1)).indicator (fun _ => K * e^2) u := by
    by_cases hu : u ∈ Set.Icc (-(R+1)) (R+1)
    · rw [Set.indicator_of_mem hu]
      exact hp u e
    · rw [Set.indicator_of_notMem hu]
      have h₁ : R + 1 < |u| := by
        rw [← not_le,abs_le]
        exact hu
      have h₂ : R < |u - e| := by
        have := abs_sub_abs_le_abs_sub u e
        linarith
      rw [hout h₂,hout (by linarith),hout' (by linarith)]
      simp
  have hi : Integrable ((Set.Icc (-(R+1)) (R+1)).indicator (fun _ : ℝ => K * e^2)) :=
    (integrable_indicator_iff measurableSet_Icc).mpr continuousOn_const.integrableOn_Icc
  refine (integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _) hi (.of_forall hle)).trans_eq ?_
  rw [integral_indicator measurableSet_Icc,setIntegral_const,
    Real.volume_real_Icc_of_le (by linarith),smul_eq_mul]
  ring

variable (hU : Group U) (hs : Strong U)

/-- The average with a shifted weight. -/
private def shifted (X : H →L[ℂ] H) (g : ℝ → ℝ) (hg : Continuous g) (hc : HasCompactSupport g)
    (s : ℝ) : H →L[ℂ] H :=
  smear hU hs X (fun t => g (t - s)) (shift_continuous hg s) (shift_compact hc s)

private theorem shifted_deriv (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) (s : ℝ) :
    HasDerivAt (shifted hU hs X g hg.continuous hc)
      ((-1:ℝ) • shifted hU hs X (deriv g) (contDiff_infty_iff_deriv.mp hg).2.continuous hc.deriv s) s := by
  obtain ⟨C,hC,hr⟩ := remainder hg hc
  have hg₁ := (contDiff_infty_iff_deriv.mp hg).2.continuous
  rw [hasDerivAt_iff_tendsto]
  have hl : Tendsto (fun r : ℝ => ‖X‖ * C * |r - s|) (𝓝 s) (𝓝 0) := by
    have h : Continuous fun r : ℝ => ‖X‖ * C * |r - s| := by fun_prop
    simpa only [sub_self,abs_zero,mul_zero] using h.tendsto s
  refine squeeze_zero' (.of_forall fun _ => by positivity) ?_ hl
  filter_upwards [Metric.closedBall_mem_nhds s one_pos] with r hr'
  have he : |r - s| ≤ 1 := by rwa [← Real.dist_eq]
  have h₁ := (shift_continuous hg.continuous r)
  have h₂ := (shift_continuous hg.continuous s)
  have h₃ := (shift_continuous hg₁ s)
  have c₁ := shift_compact hc r
  have c₂ := shift_compact hc s
  have c₃ := shift_compact hc.deriv s
  have k₁ : Continuous fun t => g (t - r) + (-1) * g (t - s) := h₁.add (continuous_const.mul h₂)
  have k₂ : HasCompactSupport fun t => g (t - r) + (-1) * g (t - s) := c₁.add c₂.mul_left
  have k₃ : Continuous fun t => (g (t - r) + (-1) * g (t - s)) + (r - s) * deriv g (t - s) :=
    k₁.add (continuous_const.mul h₃)
  have k₄ : HasCompactSupport fun t => (g (t - r) + (-1) * g (t - s)) + (r - s) * deriv g (t - s) :=
    k₂.add c₃.mul_left
  have hc₁ := smear_comb (X := X) hU hs k₁ k₂ h₃ c₃ (r - s) k₃ k₄
  have hc₂ := smear_comb (X := X) hU hs h₁ c₁ h₂ c₂ (-1) k₁ k₂
  have hd : shifted hU hs X g hg.continuous hc r - shifted hU hs X g hg.continuous hc s -
      (r - s) • ((-1:ℝ) • shifted hU hs X (deriv g) hg₁ hc.deriv s) =
      smear hU hs X (fun t => (g (t - r) + (-1) * g (t - s)) + (r - s) * deriv g (t - s)) k₃ k₄ := by
    rw [hc₁,hc₂]
    change smear hU hs X _ h₁ c₁ - smear hU hs X _ h₂ c₂ - (r - s) • ((-1:ℝ) • smear hU hs X _ h₃ c₃) =
      smear hU hs X _ h₁ c₁ + (-1:ℝ) • smear hU hs X _ h₂ c₂ + (r - s) • smear hU hs X _ h₃ c₃
    module
  have hn := smear_norm (X := X) hU hs k₃ k₄
  have hi := hr s (r - s) he
  rw [add_sub_cancel] at hi
  rw [hd]
  have hb := hn.trans (mul_le_mul_of_nonneg_left hi (norm_nonneg X))
  have hf (n : ℝ) (h : n ≤ ‖X‖ * (C * (r - s)^2)) : ‖r - s‖⁻¹ * n ≤ ‖X‖ * C * |r - s| := by
    rcases (abs_nonneg (r - s)).eq_or_lt with hz | hp
    · rw [Real.norm_eq_abs,← hz,inv_zero,zero_mul,mul_zero]
    · rw [Real.norm_eq_abs,inv_mul_le_iff₀ hp]
      refine h.trans_eq ?_
      rw [← sq_abs (r - s)]
      ring
  exact hf _ hb

private theorem shifted_smooth (n : ℕ) (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) :
    ContDiff ℝ n (shifted hU hs X g hg.continuous hc) := by
  induction n generalizing g with
  | zero =>
    exact contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun s =>
      (shifted_deriv hU hs hg hc s).continuousAt)
  | succ n ih =>
    rw [Nat.cast_succ]
    refine contDiff_succ_iff_deriv.mpr ⟨fun s => (shifted_deriv hU hs hg hc s).differentiableAt,
      fun h => absurd h (by simp),?_⟩
    have hg' := (contDiff_infty_iff_deriv.mp hg).2
    have he : deriv (shifted hU hs X g hg.continuous hc) =
        fun s => (-1:ℝ) • shifted hU hs X (deriv g) hg'.continuous hc.deriv s :=
      funext fun s => (shifted_deriv hU hs hg hc s).deriv
    rw [he]
    exact (ih hg' hc.deriv).const_smul (-1:ℝ)

/-- A smooth average of an operator is a smooth element of every algebra which
contains the moved operators near the support of the weight. -/
theorem smear_smooth (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g)
    (hN : ∀ᶠ s in 𝓝 (0:ℝ), ∀ t, g (t - s) ≠ 0 → moved U X t ∈ N) :
    smear hU hs X g hg.continuous hc ∈ smooth U N := by
  have he : moved U (smear hU hs X g hg.continuous hc) = shifted hU hs X g hg.continuous hc :=
    funext fun s => moved_smear hU hs hg.continuous hc s _ _
  refine mem_smooth.mpr ⟨?_,?_⟩
  · rw [he]
    exact contDiff_infty.mpr fun n => shifted_smooth hU hs n hg hc
  · filter_upwards [hN] with s ht
    rw [he]
    exact smear_mem hU hs _ _ ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial
