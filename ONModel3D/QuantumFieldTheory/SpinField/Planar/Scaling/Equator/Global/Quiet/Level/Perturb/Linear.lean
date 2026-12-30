module

public import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! A linear equation with an entire coefficient in a Banach algebra. The
iterated integrals along rays converge on every disk and give an entire
solution. The equation with the opposite sign gives its inverse. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Perturb

open Metric Set
open scoped Topology

variable {B : Type*} [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B]

private def ray (f : ℂ → B) (z : ℂ) : B := ∫ s in (0:ℝ)..1, z • f (s * z)

private theorem ray_deriv {f : ℂ → B} (hf : Differentiable ℂ f) (z : ℂ) :
    HasDerivAt (ray f) (f z) z := by
  obtain ⟨g,hg⟩ := (hf.differentiableOn (s := ball 0 (‖z‖+1))).isExactOn_ball
  have he : ∀ w ∈ ball (0:ℂ) (‖z‖+1), ray f w = g w - g 0 := by
    intro w hw
    have hd (s : ℝ) (hs : s ∈ uIcc (0:ℝ) 1) :
        HasDerivAt (fun s : ℝ => g (s * w)) (w • f (s * w)) s := by
      rw [uIcc_of_le zero_le_one] at hs
      have hm : (s:ℂ) * w ∈ ball (0:ℂ) (‖z‖+1) := by
        rw [mem_ball_zero_iff] at hw ⊢
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1]
        exact (mul_le_of_le_one_left (norm_nonneg _) hs.2).trans_lt hw
      have h₁ : HasDerivAt (fun s : ℝ => (s:ℂ) * w) (1 * w) s :=
        (Complex.ofRealCLM.hasDerivAt (x := s)).mul_const w
      rw [one_mul] at h₁
      exact (hg _ hm).scomp_of_eq s h₁ rfl
    have hc : Continuous fun s : ℝ => w • f (s * w) :=
      continuous_const.smul (hf.continuous.comp (by fun_prop))
    have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _)
    rw [ray, hi]
    simp only [Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul]
  have hz : z ∈ ball (0:ℂ) (‖z‖+1) := by
    rw [mem_ball_zero_iff]
    linarith only
  exact ((hg z hz).sub_const (g 0)).congr_of_eventuallyEq
    (Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) he)

private def term (V : ℂ → B) : ℕ → ℂ → B
  | 0 => fun _ => 1
  | n+1 => ray fun z => term V n z * V z

private theorem term_entire {V : ℂ → B} (hV : Differentiable ℂ V) :
    ∀ n, Differentiable ℂ (term V n)
  | 0 => differentiable_const _
  | n+1 => fun z => (ray_deriv ((term_entire hV n).mul hV) z).differentiableAt

omit [CompleteSpace B] in
private theorem term_bound {V : ℂ → B} {R C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ z ∈ closedBall (0:ℂ) R, ‖V z‖ ≤ C) (n : ℕ) :
    ∀ z ∈ closedBall (0:ℂ) R, ‖term V n z‖ ≤ ‖(1:B)‖ * ((C * ‖z‖) ^ n / n.factorial) := by
  induction n with
  | zero => intro z _; simp [term]
  | succ n ih =>
    intro z hz
    have hs (s : ℝ) (hs : s ∈ Ioc (0:ℝ) 1) : ‖z • (term V n (s*z) * V (s*z))‖ ≤
        ‖(1:B)‖ * ((C*‖z‖)^(n+1) / n.factorial) * s^n := by
      have hn : ‖(s:ℂ)*z‖ = s*‖z‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1.le]
      have hm : (s:ℂ)*z ∈ closedBall (0:ℂ) R := by
        rw [mem_closedBall_zero_iff] at hz ⊢
        rw [hn]
        exact (mul_le_of_le_one_left (norm_nonneg _) hs.2).trans hz
      have h₁ := ih _ hm
      rw [hn] at h₁
      rw [norm_smul]
      refine (mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans
        (mul_le_mul h₁ (hb _ hm) (norm_nonneg _) (by have := hs.1.le; positivity)))
        (norm_nonneg z)).trans_eq ?_
      rw [show C*(s*‖z‖) = C*‖z‖*s by ring, mul_pow, pow_succ]
      ring
    have hi := intervalIntegral.norm_integral_le_of_norm_le (μ := MeasureTheory.volume) zero_le_one
      (.of_forall hs) ((show Continuous fun s : ℝ =>
        ‖(1:B)‖ * ((C*‖z‖)^(n+1) / n.factorial) * s^n by fun_prop).intervalIntegrable 0 1)
    refine hi.trans_eq ?_
    rw [intervalIntegral.integral_const_mul, integral_pow, Nat.factorial_succ]
    push_cast
    field_simp
    simp

/-- The entire solution with value one at the origin. -/
theorem exists_solution {V : ℂ → B} (hV : Differentiable ℂ V) :
    ∃ A : ℂ → B, A 0 = 1 ∧ ∀ z, HasDerivAt A (A z * V z) z := by
  refine ⟨fun z => ∑' n, term V n z,?_,fun z => ?_⟩
  · change ∑' n, term V n 0 = 1
    rw [tsum_eq_single 0 fun n hn => ?_]
    · rfl
    · obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
      change ray _ 0 = 0
      simp [ray]
  let R := ‖z‖+1
  have hR : 0 ≤ R := by positivity
  obtain ⟨C,hC₀,hC⟩ : ∃ C : ℝ, 0 ≤ C ∧ ∀ w ∈ closedBall (0:ℂ) R, ‖V w‖ ≤ C := by
    obtain ⟨C,hC⟩ := (isCompact_closedBall (0:ℂ) R).bddAbove_image hV.continuous.norm.continuousOn
    exact ⟨C,(norm_nonneg _).trans (hC ⟨0,mem_closedBall_self hR,rfl⟩),fun w hw => hC ⟨w,hw,rfl⟩⟩
  let u (n : ℕ) := ‖(1:B)‖ * ((C*R)^n / n.factorial)
  have hu : Summable u := (Real.summable_pow_div_factorial (C*R)).mul_left _
  have hb (n : ℕ) (w : ℂ) (hw : w ∈ ball (0:ℂ) R) : ‖term V n w‖ ≤ u n := by
    refine (term_bound hC₀ hC n w (ball_subset_closedBall hw)).trans ?_
    have hn : ‖w‖ ≤ R := (mem_ball_zero_iff.mp hw).le
    dsimp only [u]
    gcongr
  let g : ℕ → ℂ → B := fun n => n.casesOn (fun _ => 0) fun n w => term V n w * V w
  have hg (n : ℕ) (w : ℂ) : HasDerivAt (term V n) (g n w) w := by
    cases n with
    | zero => exact hasDerivAt_const _ _
    | succ n => exact ray_deriv ((term_entire hV n).mul hV) w
  let v : ℕ → ℝ := fun n => n.casesOn 0 fun n => u n * C
  have hv : Summable v := (summable_nat_add_iff 1).mp (hu.mul_right C)
  have hgv (n : ℕ) (w : ℂ) (hw : w ∈ ball (0:ℂ) R) : ‖g n w‖ ≤ v n := by
    cases n with
    | zero => exact (norm_zero (E := B)).le
    | succ n => exact (norm_mul_le _ _).trans (mul_le_mul (hb n w hw)
        (hC w (ball_subset_closedBall hw)) (norm_nonneg _) (by positivity))
  have hz : z ∈ ball (0:ℂ) R := by
    rw [mem_ball_zero_iff]
    exact lt_add_one _
  have hd := hasDerivAt_tsum_of_isPreconnected hv isOpen_ball (convex_ball (0:ℂ) R).isPreconnected
    (fun n w _ => hg n w) hgv hz (.of_norm_bounded hu fun n => hb n z hz) hz
  have hs : Summable fun n => term V n z := .of_norm_bounded hu fun n => hb n z hz
  have he : ∑' n, g n z = (∑' n, term V n z) * V z := by
    rw [(Summable.of_norm_bounded hv fun n => hgv n z hz).tsum_eq_zero_add]
    change 0 + ∑' n, term V n z * V z = _
    rw [zero_add, hs.tsum_mul_right]
  rwa [he] at hd

omit [CompleteSpace B] in
/-- A function without derivative is constant. -/
theorem constant {F : ℂ → B} (h : ∀ z, HasDerivAt F 0 z) (z : ℂ) : F z = F 0 :=
  is_const_of_deriv_eq_zero (fun z => (h z).differentiableAt) (fun z => (h z).deriv) z 0

/-- The solution is invertible, and its inverse solves the equation with
the opposite sign on the other side. -/
theorem exists_inverse {V A : ℂ → B} (hV : Differentiable ℂ V) (hA : A 0 = 1)
    (hd : ∀ z, HasDerivAt A (A z * V z) z) :
    ∃ W : ℂ → B, (∀ z, HasDerivAt W (-(V z * W z)) z) ∧ ∀ z, A z * W z = 1 ∧ W z * A z = 1 := by
  obtain ⟨U,hU,hU'⟩ := exists_solution (V := fun z => -MulOpposite.op (V z))
    ((MulOpposite.opContinuousLinearEquiv ℂ).differentiable.comp hV).neg
  let W (z : ℂ) : B := (U z).unop
  have hW : ∀ z, HasDerivAt W (-(V z * W z)) z := fun z => by
    have h := (MulOpposite.opContinuousLinearEquiv ℂ (M := B)).symm.hasFDerivAt.comp_hasDerivAt z (hU' z)
    refine h.congr_deriv ?_
    change (U z * -MulOpposite.op (V z)).unop = _
    rw [mul_neg, MulOpposite.unop_neg, MulOpposite.unop_mul, MulOpposite.unop_op]
  have h₁ (z : ℂ) : A z * W z = 1 := by
    have hc := constant (F := fun z => A z * W z) (fun z => by
      refine ((hd z).mul (hW z)).congr_deriv ?_
      rw [mul_neg, mul_assoc, add_neg_cancel]) z
    rw [hc, hA, one_mul]
    change (U 0).unop = 1
    rw [hU, MulOpposite.unop_one]
  refine ⟨W,hW,fun z => ⟨h₁ z,?_⟩⟩
  let e (s : ℝ) : B := 1 - W (s*z) * A (s*z)
  have hc : Continuous e := by
    have ha : Continuous A := continuous_iff_continuousAt.mpr fun w => (hd w).continuousAt
    have hw : Continuous W := continuous_iff_continuousAt.mpr fun w => (hW w).continuousAt
    dsimp only [e]
    fun_prop
  have hi (s : ℝ) : e s * e s = e s := by
    have hp : W (s*z) * A (s*z) * (W (s*z) * A (s*z)) = W (s*z) * A (s*z) := by
      rw [mul_assoc, ← mul_assoc (A _), h₁, one_mul]
    dsimp only [e]
    rw [sub_mul, one_mul, mul_sub, mul_one, hp, sub_self, sub_zero]
  have h0 : e 0 = 0 := by
    dsimp only [e]
    rw [Complex.ofReal_zero, zero_mul, hA, mul_one]
    change 1 - (U 0).unop = 0
    rw [hU, MulOpposite.unop_one, sub_self]
  have h1 : e 1 = 0 := by
    by_contra hne
    have hp := norm_pos_iff.mpr hne
    have hn : 1 ≤ ‖e 1‖ := by
      have h := norm_mul_le (e 1) (e 1)
      rw [hi] at h
      exact (le_mul_iff_one_le_left hp).mp h
    obtain ⟨s,_,hs⟩ := intermediate_value_Icc zero_le_one hc.norm.continuousOn
      (show (1/2:ℝ) ∈ Icc ‖e 0‖ ‖e 1‖ from ⟨by rw [h0, norm_zero]; norm_num,by linarith only [hn]⟩)
    have h := norm_mul_le (e s) (e s)
    rw [hi] at h
    dsimp only at hs
    rw [hs] at h
    norm_num at h
  dsimp only [e] at h1
  rw [Complex.ofReal_one, one_mul] at h1
  exact (sub_eq_zero.mp h1).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Perturb
