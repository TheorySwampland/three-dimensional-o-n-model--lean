module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Projection.Operator
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Interpolate consecutive bounded approximations against their
quadratic errors. The resulting summable increments give a uniform
moment bound before passage to convergence in measure. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Plane.Vertex

open MeasureTheory Filter
open scoped Topology ENNReal

variable {Ω : Type*} {U : MeasurableSpace Ω} [M : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem project_bound (hu : U ≤ M) {F : Lp ℝ 2 μ}
    {C : ℝ} (h : ∀ᵐ ω ∂μ, |F ω| ≤ C) :
    ∀ᵐ ω ∂μ, |Projection.operator μ hu F ω| ≤ C := by
  have hh : ∀ᵐ ω ∂μ, ‖F ω‖ ≤ C := by simpa only [Real.norm_eq_abs] using h
  filter_upwards [Projection.represents hu F,
    ae_bdd_norm_condExp_of_ae_bdd_norm (m := U) hh] with ω he hb
  rw [he,← Real.norm_eq_abs]
  exact hb

omit [IsProbabilityMeasure μ] in
private theorem power_eq {p : ℕ} (hp : 0 < p) (X : Lp ℝ 2 μ) :
    lpNorm X p μ ^ p = ∫ ω, ‖X ω‖^p ∂μ := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (by positivity) (by simp)
    (Lp.memLp X).aestronglyMeasurable,ENNReal.toReal_natCast]
  simp only [Real.rpow_natCast]
  exact Real.rpow_inv_natCast_pow (integral_nonneg fun ω => by positivity) hp.ne'

omit [IsProbabilityMeasure μ] in
private theorem moment_bound {p : ℕ} (hp : 2 ≤ p) (X : Lp ℝ 2 μ)
    {B : ℝ} (hX : ∀ᵐ ω ∂μ, ‖X ω‖ ≤ B) :
    lpNorm X p μ ^ p ≤ B^(p-2) * ‖X‖^2 := by
  have hs : (∫ ω, ‖X ω‖^2 ∂μ) = ‖X‖^2 := by
    simpa only [Nat.cast_ofNat,← toReal_eLpNorm,Lp.norm_def] using
      (power_eq (p := 2) (by decide) X).symm
  rw [power_eq (by omega : 0 < p),← hs,← integral_const_mul]
  refine integral_mono_of_nonneg (.of_forall fun _ => by positivity)
    (((memLp_two_iff_integrable_sq_norm (Lp.memLp X).aestronglyMeasurable).mp (Lp.memLp X)).const_mul _) ?_
  filter_upwards [hX] with ω hω
  change ‖X ω‖^p ≤ B^(p-2) * ‖X ω‖^2
  calc
    _ = ‖X ω‖^(p-2) * ‖X ω‖^2 := by rw [← pow_add,Nat.sub_add_cancel hp]
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hω _) (sq_nonneg _)

private theorem ratio {p : ℕ} (hp : 2 ≤ p) {C : ℝ} (hC : 0 ≤ C) (n : ℕ) :
    (9*C*(8:ℝ)^n)^(p-2) * (9*C*((1/8:ℝ)^p)^n)^2 ≤ (9*C*(1/8:ℝ)^n)^p := by
  have hr : 0 ≤ (1/8:ℝ)^n := by positivity
  have ht : (1/8:ℝ)^n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  rw [mul_pow (9*C),mul_pow (9*C),mul_pow (9*C),mul_mul_mul_comm,← pow_add,Nat.sub_add_cancel hp,
    pow_right_comm (1/8:ℝ) p n]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  let r := (1/8:ℝ)^n
  calc
    ((8:ℝ)^n)^(p-2)*(r^p)^2 = (((8:ℝ)^n)^(p-2)*r^p) * r^p := by ring
    _ ≤ _ := mul_le_of_le_one_left (by positivity) (by
      refine (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 8)) (Nat.sub_le p 2))
        (pow_nonneg hr _)).trans_eq ?_
      rw [← mul_pow,show (8:ℝ)^n*r = 1 by unfold r; rw [← mul_pow]; norm_num,one_pow])

variable {Y : ℕ → Lp ℝ 2 μ} {F : Lp ℝ 2 μ} {p : ℕ} {C : ℝ}

omit [IsProbabilityMeasure μ] in
private theorem increment (hp : 2 ≤ p) (hc : 0 ≤ C)
    (hY : ∀ n, ∀ᵐ ω ∂μ, |Y n ω| ≤ C * ((2:ℝ)^3)^n)
    (hF : ∀ n, ‖F - Y n‖ ≤ C * ((1/2:ℝ)^(3*p))^n) (n : ℕ) :
    lpNorm (Y (n+1) - Y n : Lp ℝ 2 μ) p μ ≤ 9*C*(1/8:ℝ)^n := by
  have hb : ∀ᵐ ω ∂μ, ‖(Y (n+1) - Y n : Lp ℝ 2 μ) ω‖ ≤ 9*C*(8:ℝ)^n := by
    filter_upwards [hY (n+1),hY n,Lp.coeFn_sub (Y (n+1)) (Y n)] with ω ha ht he
    rw [he,Pi.sub_apply,Real.norm_eq_abs]
    have h := (abs_sub _ _).trans (add_le_add ha ht)
    rw [pow_succ] at h
    exact h.trans_eq (by ring_nf)
  have he : ‖Y (n+1) - Y n‖ ≤ 9*C*((1/8:ℝ)^p)^n := by
    have h := (norm_sub_le_norm_sub_add_norm_sub (Y (n+1)) F (Y n))
    rw [norm_sub_rev _ F] at h
    have hr : (1/2:ℝ)^(3*p) = (1/8:ℝ)^p := by rw [pow_mul]; norm_num
    have h' := h.trans (add_le_add (hF (n+1)) (hF n))
    rw [hr,pow_succ] at h'
    refine h'.trans ?_
    have hu : (1/8:ℝ)^p ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    nlinarith only [mul_le_mul_of_nonneg_left hu
      (show 0 ≤ C * ((1/8:ℝ)^p)^n by positivity),show 0 ≤ C * ((1/8:ℝ)^p)^n by positivity]
  refine (pow_le_pow_iff_left₀ lpNorm_nonneg (by positivity) (show p ≠ 0 by omega)).mp ?_
  exact (moment_bound hp _ hb).trans ((mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) he 2) (by positivity)).trans (ratio hp hc n))

theorem interpolation {F : Lp ℝ 2 μ} {p : ℕ} (hp : 2 ≤ p) {Y : ℕ → Lp ℝ 2 μ}
    {C : ℝ} (hC : 0 ≤ C)
    (hY : ∀ n, ∀ᵐ ω ∂μ, |Y n ω| ≤ C * ((2:ℝ)^3)^n)
    (hF : ∀ n, ‖F - Y n‖ ≤ C * ((1/2:ℝ)^(3*p))^n) : MemLp F p μ := by
  have hy (n) : MemLp (Y n) p μ :=
    MemLp.of_bound (Lp.memLp _).aestronglyMeasurable _ (by simpa only [Real.norm_eq_abs] using hY n)
  have hs (n) : lpNorm (Y n) p μ ≤ lpNorm (Y 0) p μ +
      ∑ i ∈ Finset.range n, 9*C*(1/8:ℝ)^i := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ,← add_assoc]
      have hz := lpNorm_le_lpNorm_add_lpNorm_sub' (f := ⇑(Y (n+1))) (hy n)
        (by exact_mod_cast (show 1 ≤ p by omega))
      rw [← toReal_eLpNorm (f := ⇑(Y (n+1)) - ⇑(Y n)),
        ← eLpNorm_congr_ae (Lp.coeFn_sub (Y (n+1)) (Y n)),toReal_eLpNorm] at hz
      exact hz.trans (add_le_add ih (increment hp hC hY hF n))
  have hg : Summable (fun n : ℕ => 9*C*(1/8:ℝ)^n) :=
    (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/8) (by norm_num)).mul_left (9*C)
  have ht : Tendsto Y atTop (𝓝 F) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hl : ((1/2:ℝ)^(3*p)) < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
    have hh := (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hl).const_mul C
    rw [mul_zero] at hh
    refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) hh
    rw [norm_sub_rev]
    exact hF n
  rw [memLp_iff]
  refine lt_of_le_of_lt (eLpNorm_le_of_tendstoInMeasure
    (.of_forall fun n => ?_) (tendstoInMeasure_of_tendsto_Lp ht)
    (fun n => (Lp.memLp _).aestronglyMeasurable))
    (ENNReal.ofReal_lt_top (r := lpNorm (Y 0) p μ + ∑' i : ℕ, 9*C*(1/8:ℝ)^i))
  rw [← ofReal_lpNorm (hy n)]
  exact ENNReal.ofReal_le_ofReal ((hs n).trans (add_le_add le_rfl
    (hg.sum_le_tsum _ fun _ _ => by positivity)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Plane.Vertex
end
