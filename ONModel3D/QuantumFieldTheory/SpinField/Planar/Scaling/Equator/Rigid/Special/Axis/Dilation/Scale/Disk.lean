module

public import UniqueCFT.Conformal.Domain.Tube
import UniqueCFT.Analysis.Modular.Periodic.StripLine
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Two matrix elements of a future translation, one on each half of a disk
centered at the origin. If their real boundary values agree they form one
holomorphic function. A bound by a power of the height on both halves gives
a bound without any loss on the concentric disk of half the radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Dilation

open UniqueCFT.Diamond.Domain Complex Filter Set
open scoped Topology ComplexConjugate InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {A : TubeAxis E} {u v a b : E} {ρ N P : ℝ} {m : ℕ} {z : ℂ}

/-- One matrix element above the real axis and one below it. -/
def glue (A : TubeAxis E) (u v a b : E) (z : ℂ) : ℂ :=
  if 0 ≤ z.im then ⟪u, A.act z a⟫_ℂ else conj ⟪v, A.act (conj z) b⟫_ℂ

/-- Agreement on a real interval. -/
def Agrees (A : TubeAxis E) (u v a b : E) (ρ : ℝ) : Prop :=
  ∀ t : ℝ, |t| ≤ ρ → ⟪u, A.act t a⟫_ℂ = conj ⟪v, A.act t b⟫_ℂ

theorem glue_upper (hz : 0 ≤ z.im) : glue A u v a b z = ⟪u, A.act z a⟫_ℂ := ite_eq_left hz

theorem glue_lower (h : Agrees A u v a b ρ) (hn : ‖z‖ ≤ ρ) (hz : z.im ≤ 0) :
    glue A u v a b z = conj ⟪v, A.act (conj z) b⟫_ℂ := by
  rcases hz.eq_or_lt with h₀ | h₀
  · have he : z = (z.re : ℂ) := Complex.ext rfl (by simpa using h₀)
    rw [glue_upper h₀.ge, he, conj_ofReal]
    exact h _ ((abs_re_le_norm z).trans hn)
  · exact ite_eq_right (not_le.mpr h₀)

theorem glue_cont (h : Agrees A u v a b ρ) :
    ContinuousOn (glue A u v a b) (Metric.closedBall 0 ρ) := by
  let s : Set ℂ := Metric.closedBall 0 ρ ∩ {z | 0 ≤ z.im}
  let t : Set ℂ := Metric.closedBall 0 ρ ∩ {z | z.im ≤ 0}
  have hs : IsClosed s := Metric.isClosed_closedBall.inter (isClosed_le continuous_const continuous_im)
  have ht : IsClosed t := Metric.isClosed_closedBall.inter (isClosed_le continuous_im continuous_const)
  have h₁ : ContinuousOn (glue A u v a b) s := by
    have hc : ContinuousOn (fun z => ⟪u, A.act z a⟫_ℂ) s :=
      (innerSL ℂ u).continuous.comp_continuousOn ((A.upper a).cont.mono inter_subset_right)
    exact hc.congr fun z hz => glue_upper hz.2
  have h₂ : ContinuousOn (glue A u v a b) t := by
    have hc : ContinuousOn (fun z => conj ⟪v, A.act (conj z) b⟫_ℂ) t := by
      refine continuous_conj.comp_continuousOn ((innerSL ℂ v).continuous.comp_continuousOn
        ((A.upper b).cont.comp continuous_conj.continuousOn fun z hz => ?_))
      change 0 ≤ (conj z).im
      rw [conj_im]
      linarith [show z.im ≤ 0 from hz.2]
    exact hc.congr fun z hz => glue_lower h (by simpa using hz.1) hz.2
  refine (h₁.union_of_isClosed h₂ hs ht).mono fun z hz => ?_
  exact (le_total 0 z.im).imp (fun h => ⟨hz,h⟩) fun h => ⟨hz,h⟩

theorem glue_diff (h : Agrees A u v a b ρ) :
    DifferentiableOn ℂ (glue A u v a b) (Metric.ball 0 ρ) := by
  have hd (w c : E) {z : ℂ} (hz : 0 < z.im) :
      DifferentiableAt ℂ (fun z => ⟪w, A.act z c⟫_ℂ) z :=
    (innerSL ℂ w).differentiableAt.comp z ((A.upper c).hol.differentiableAt
      ((isOpen_lt continuous_const continuous_im).mem_nhds hz))
  refine UniqueCFT.Modular.differentiableOn_of_horizontal (a := 0) Metric.isOpen_ball
    ((glue_cont h).mono Metric.ball_subset_closedBall) fun z _ hz => ?_
  rcases lt_or_gt_of_ne hz with h₀ | h₀
  · have hc : DifferentiableAt ℂ (conj ∘ (fun z => ⟪v, A.act z b⟫_ℂ) ∘ conj) z :=
      differentiableAt_conj_conj_iff.mpr (hd v b (by rw [conj_im]; linarith))
    refine hc.congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_im continuous_const).mem_nhds h₀] with w hw
    exact ite_eq_right (not_le.mpr hw)
  · refine (hd u a h₀).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_const continuous_im).mem_nhds h₀] with w hw
    exact glue_upper (le_of_lt hw)

/-- The weight that cancels the singularity on the circle. -/
private theorem weight (hρ : 0 < ρ) (hz : ‖z‖ = ρ) : ‖1 - (z/ρ)^2‖ = 2*|z.im|/ρ := by
  have hc : (ρ:ℂ) ≠ 0 := ofReal_ne_zero.mpr hρ.ne'
  have hn : z * conj z = (ρ:ℂ)^2 := by
    rw [mul_conj, normSq_eq_norm_sq, hz, ofReal_pow]
  have he : 1 - (z/ρ)^2 = z * -(z - conj z) / (ρ:ℂ)^2 := by
    rw [eq_div_iff (pow_ne_zero 2 hc), sub_mul, one_mul, div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 hc),
      ← hn]
    ring
  rw [he, sub_conj, norm_div, norm_mul, norm_neg, norm_mul, norm_I, mul_one, hz, norm_pow,
    norm_real, norm_real, Real.norm_of_nonneg hρ.le, Real.norm_eq_abs, abs_mul, abs_two]
  field_simp

theorem glue_bound (hρ : 0 < ρ) (h : Agrees A u v a b ρ) (hu : ‖u‖ ≤ N) (hv : ‖v‖ ≤ N)
    (hP : 0 ≤ P) (h₀ : m = 0 → ‖a‖ ≤ P)
    (ha : ∀ z : ℂ, 0 < z.im → ‖z‖ ≤ ρ → ‖A.act z a‖ ≤ P * (ρ/z.im)^m)
    (hb : ∀ z : ℂ, 0 < z.im → ‖z‖ ≤ ρ → ‖A.act z b‖ ≤ P * (ρ/z.im)^m)
    (hz : ‖z‖ ≤ ρ/2) : ‖glue A u v a b z‖ ≤ N * P * 3^m := by
  have hN : 0 ≤ N := (norm_nonneg u).trans hu
  let p (z : ℂ) : ℂ := (1 - (z/ρ)^2)^m * glue A u v a b z
  have hw : Differentiable ℂ fun z : ℂ => (1 - (z/ρ)^2)^m := by fun_prop
  have hd : DiffContOnCl ℂ p (Metric.ball 0 ρ) := by
    refine ⟨hw.differentiableOn.mul (glue_diff h), ?_⟩
    rw [closure_ball _ hρ.ne']
    exact hw.continuous.continuousOn.mul (glue_cont h)
  have hs (z : ℂ) (hz : z ∈ frontier (Metric.ball (0:ℂ) ρ)) : ‖p z‖ ≤ N * P * 2^m := by
    rw [frontier_ball _ hρ.ne', mem_sphere_zero_iff_norm] at hz
    have hg (hi : z.im ≠ 0) : ‖glue A u v a b z‖ ≤ N * (P * (ρ/|z.im|)^m) := by
      rcases lt_or_gt_of_ne hi with h' | h'
      · have hc : 0 < (conj z).im := by rw [conj_im]; linarith
        have hk := hb (conj z) hc (by rw [norm_conj]; exact hz.le)
        rw [conj_im] at hk
        rw [glue_lower h hz.le h'.le, norm_conj, abs_of_neg h']
        exact (norm_inner_le_norm _ _).trans (mul_le_mul hv hk (norm_nonneg _) hN)
      · rw [glue_upper h'.le, abs_of_pos h']
        exact (norm_inner_le_norm _ _).trans (mul_le_mul hu (ha z h' hz.le) (norm_nonneg _) hN)
    change ‖(1 - (z/ρ)^2)^m * glue A u v a b z‖ ≤ _
    rw [norm_mul, norm_pow, weight hρ hz]
    by_cases hi : z.im = 0
    · rcases m.eq_zero_or_pos with rfl | hm
      · rw [pow_zero, one_mul, pow_zero, mul_one, glue_upper hi.ge]
        exact (norm_inner_le_norm _ _).trans (mul_le_mul hu
          ((A.contract hi.ge a).trans (h₀ rfl)) (norm_nonneg _) hN)
      · rw [hi, abs_zero, mul_zero, zero_div, zero_pow hm.ne', zero_mul]
        positivity
    · have hp : 0 < |z.im| := abs_pos.mpr hi
      refine (mul_le_mul_of_nonneg_left (hg hi) (by positivity)).trans_eq ?_
      rw [show (2*|z.im|/ρ)^m * (N * (P * (ρ/|z.im|)^m)) =
        N * P * ((2*|z.im|/ρ) * (ρ/|z.im|))^m by rw [mul_pow]; ring]
      congr 2
      field_simp
  have hm := norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball hd hs (z := z)
    (by rw [closure_ball _ hρ.ne']; simpa using hz.trans (by linarith))
  change ‖(1 - (z/ρ)^2)^m * glue A u v a b z‖ ≤ _ at hm
  have hq : (2/3 : ℝ) ≤ ‖1 - (z/ρ)^2‖ := by
    have h₁ : ‖(z/ρ)^2‖ ≤ 1/4 := by
      have h₂ : ‖z/ρ‖ ≤ 1/2 := by
        rw [norm_div, norm_real, Real.norm_of_nonneg hρ.le, div_le_iff₀ hρ]
        linarith
      rw [norm_pow]
      exact (pow_le_pow_left₀ (norm_nonneg _) h₂ 2).trans_eq (by norm_num)
    have h₃ := norm_sub_norm_le (1:ℂ) ((z/ρ)^2)
    rw [norm_one] at h₃
    linarith
  rw [norm_mul, norm_pow] at hm
  have hl := (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hq m)
    (norm_nonneg (glue A u v a b z))).trans hm
  have hk := mul_le_mul_of_nonneg_left hl (show (0:ℝ) ≤ (3/2)^m by positivity)
  rw [← mul_assoc, ← mul_pow, show (3/2:ℝ)*(2/3) = 1 by norm_num, one_pow, one_mul] at hk
  refine hk.trans_eq ?_
  rw [show (3:ℝ) = 3/2*2 by norm_num, mul_pow]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Dilation
end
