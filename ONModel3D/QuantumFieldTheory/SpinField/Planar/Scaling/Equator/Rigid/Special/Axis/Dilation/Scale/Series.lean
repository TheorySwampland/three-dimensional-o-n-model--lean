module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Dilation.Scale.Gap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Dilation.Scale.Disk
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The orbit of a smooth local vector under the dilation group is given by
its Taylor series when it is tested on the commutant of a larger double cone.
The series converges at a radius which does not depend on the localization. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Dilation

open UniqueCFT.Diamond.Domain UniqueCFT.Geometry.Wedge UniqueCFT.Modular
open UniqueCFT.Modular.Inclusion (Ground StandardAt)
open Complex Filter Set
open _root_.QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Dilation.Opposite
open scoped Topology ComplexConjugate Nat InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {G : Ground E} {T : Translation E} {R : ℝ → Motion E} {ρ σ r t B C : ℝ} {x y : E} {z : ℂ}

omit [CompleteSpace E] in
private theorem remainder {v : ℕ → ℝ → E}
    (hd : ∀ m, ∀ t ∈ Icc 0 r, HasDerivAt (v m) (v (m+1) t) t)
    (hb : ∀ m, ∀ t ∈ Icc 0 r, ‖v m t‖ ≤ B * m ! * C^m) (M i : ℕ) {t : ℝ} (ht : t ∈ Icc 0 r) :
    ‖v i t - ∑ j ∈ Finset.range M, (t^j / j ! : ℝ) • v (i+j) 0‖ ≤
      B * (i+M)! * C^(i+M) * (t^M / M !) := by
  induction M generalizing i t with
  | zero => simpa using hb i t ht
  | succ M ih =>
    have hs (u : ℝ) : HasDerivAt
        (fun u => ∑ j ∈ Finset.range (M+1), (u^j / j ! : ℝ) • v (i+j) 0)
        (∑ j ∈ Finset.range M, (u^j / j ! : ℝ) • v (i+1+j) 0) u := by
      simp only [Finset.sum_range_succ', pow_zero]
      have h₁ := HasDerivAt.fun_sum (u := Finset.range M) (x := u)
        (A := fun j u => (u^(j+1) / (j+1)! : ℝ) • v (i+(j+1)) 0)
        (A' := fun j => (u^j / j ! : ℝ) • v (i+1+j) 0) fun j _ => by
          rw [show i+1+j = i+(j+1) by omega]
          refine HasDerivAt.smul_const (((hasDerivAt_pow (j+1) u).div_const _).congr_deriv ?_) _
          rw [Nat.factorial_succ]
          push_cast
          have : ((j:ℝ)+1) ≠ 0 := by positivity
          field_simp
      exact h₁.add_const _
    refine image_norm_le_of_norm_deriv_right_le_deriv_boundary (a := 0) (b := t)
      (f := fun u => v i u - ∑ j ∈ Finset.range (M+1), (u^j / j ! : ℝ) • v (i+j) 0)
      (f' := fun u => v (i+1) u - ∑ j ∈ Finset.range M, (u^j / j ! : ℝ) • v (i+1+j) 0)
      (B := fun u => B * (i+(M+1))! * C^(i+(M+1)) * (u^(M+1) / (M+1)!))
      (B' := fun u => B * (i+(M+1))! * C^(i+(M+1)) * (u^M / M !))
      (fun u hu => ((hd i u ⟨hu.1,hu.2.trans ht.2⟩).sub (hs u)).continuousAt.continuousWithinAt)
      (fun u hu => ((hd i u ⟨hu.1,hu.2.le.trans ht.2⟩).sub (hs u)).hasDerivWithinAt)
      ?_ (fun u => ?_) (fun u hu => ?_) (right_mem_Icc.mpr ht.1)
    · simp [Finset.sum_range_succ']
    · refine (((hasDerivAt_pow (M+1) u).div_const _).const_mul _).congr_deriv ?_
      rw [Nat.factorial_succ M]
      push_cast
      have : ((M:ℝ)+1) ≠ 0 := by positivity
      field_simp
    · have h := ih (i+1) (t := u) ⟨hu.1,hu.2.le.trans ht.2⟩
      rwa [show i+1+M = i+(M+1) by omega] at h

/-- Uniform factorial bounds give convergence of the Taylor series. -/
theorem taylor_sum {v : ℕ → ℝ → E} (hr : 0 ≤ r) (hC : 0 ≤ C)
    (hd : ∀ m, ∀ t ∈ Icc 0 r, HasDerivAt (v m) (v (m+1) t) t)
    (hb : ∀ m, ∀ t ∈ Icc 0 r, ‖v m t‖ ≤ B * m ! * C^m) (hs : C*r < 1) :
    HasSum (fun m => (r^m / m ! : ℝ) • v m 0) (v 0 r) := by
  have hq : 0 ≤ C*r := mul_nonneg hC hr
  have hsum : Summable (fun m => (r^m / m ! : ℝ) • v m 0) := by
    refine Summable.of_norm_bounded ((summable_geometric_of_lt_one hq hs).mul_left B) fun m => ?_
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    refine (mul_le_mul_of_nonneg_left (hb m 0 ⟨le_rfl,hr⟩) (by positivity)).trans_eq ?_
    have : ((m ! : ℕ) : ℝ) ≠ 0 := by positivity
    rw [mul_pow]
    field_simp
  refine (hsum.hasSum_iff_tendsto_nat).mpr ?_
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun M => ?_)
    (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq hs).const_mul B)
  rw [norm_sub_rev]
  have h := remainder hd hb M 0 (t := r) ⟨hr,le_rfl⟩
  simp only [zero_add] at h
  refine h.trans_eq ?_
  have : ((M ! : ℕ) : ℝ) ≠ 0 := by positivity
  rw [mul_pow]
  field_simp

namespace Speed

variable (h : Speed G T) (S : Space G T R)

include h S

theorem iterate_local (hρ : 0 < ρ) (hσ : ρ < σ) (hl : Local G T ρ x y) (m : ℕ) :
    Local G T σ ((velocity (flow h.future))^[m] x) ((velocity (flow h.future))^[m] y) := by
  induction m generalizing σ with
  | zero => exact hl.mono hσ.le
  | succ m ih =>
    simp only [Function.iterate_succ_apply']
    exact h.repeated S (by linarith) (by linarith : (ρ+σ)/2 < σ) (ih (by linarith))

omit h S in
private theorem exp_near (ht : |t| ≤ 1/1000) : 1/2 ≤ Real.exp t ∧ Real.exp t ≤ 2 := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp ht
  have h₃ := Real.add_one_le_exp t
  have h₄ := Real.add_one_le_exp (-t)
  refine ⟨by linarith, ?_⟩
  have h₅ : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  nlinarith [Real.exp_pos t]

/-- Convergence of the vector series after a heat time of the size of the region. -/
theorem heated_series (hρ : 0 < ρ) (hl : Local G T ρ x y) (hr : |r| ≤ 1/1000)
    (hz : ρ/8 ≤ z.im) (hz' : ‖z‖ ≤ ρ/2) :
    HasSum (fun m => (r^m / m ! : ℝ) • S.clock.act z ((velocity (flow h.future))^[m] x))
      (S.clock.act z (motion (standard h.future.1 h.future.2) r x)) := by
  let K := standard h.future.1 h.future.2
  obtain ⟨e, he, her⟩ : ∃ e : ℝ, |e| = 1 ∧ e * |r| = r := by
    rcases le_total 0 r with h | h
    · exact ⟨1, abs_one, by rw [abs_of_nonneg h, one_mul]⟩
    · exact ⟨-1, by rw [abs_neg, abs_one], by rw [abs_of_nonpos h]; ring⟩
  have hp : 0 < z.im := lt_of_lt_of_le (by positivity) hz
  let v (m : ℕ) (t : ℝ) : E := (e^m : ℝ) • S.clock.act z (motion K (e*t)
    ((velocity (flow h.future))^[m] x))
  have hsum := taylor_sum (v := v) (r := |r|) (B := max ‖x‖ ‖y‖) (C := 640) (abs_nonneg r)
    (by norm_num) (fun m t _ => ?_) (fun m t ht => ?_) (by linarith)
  · have h₀ : v 0 |r| = S.clock.act z (motion K r x) := by
      simp only [v, pow_zero, one_smul, Function.iterate_zero, id_eq, her]
    rw [h₀] at hsum
    refine hsum.congr_fun fun m => ?_
    simp only [v, mul_zero, motion_zero, smul_smul]
    congr 1
    conv_lhs => rw [← her, mul_pow]
    ring
  · have hd := h.iterate_derivative S ⟨ρ, hρ, y, hl⟩ m (e*t)
    have hc := HasDerivAt.scomp (h := fun t : ℝ => e*t) t hd ((hasDerivAt_id t).const_mul e)
    have hf := (((S.clock.act z).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t hc).const_smul
      (e^m : ℝ)
    refine hf.congr_deriv ?_
    simp only [v, mul_one, map_smul, smul_smul, pow_succ]
    rfl
  · have hq : |e*t| ≤ 1/1000 := by
      rw [abs_mul, he, one_mul, abs_of_nonneg ht.1]
      exact ht.2.trans hr
    obtain ⟨h₁,h₂⟩ := exp_near (t := -(e*t)) (by rwa [abs_neg])
    let w : ℂ := (Real.exp (-(e*t)) : ℂ) * z
    have hw : w.im = Real.exp (-(e*t)) * z.im := by unfold w; rw [im_ofReal_mul]
    have hi : ρ/16 ≤ w.im := by rw [hw]; nlinarith
    have hn : ‖w‖ ≤ ρ := by
      unfold w
      rw [norm_mul, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      nlinarith [norm_nonneg z]
    have hm : S.clock.act z (motion K (e*t) ((velocity (flow h.future))^[m] x)) =
        motion K (e*t) (S.clock.act w ((velocity (flow h.future))^[m] x)) := by
      refine ((S.scale_act (V := (motion K (e*t)).toContinuousLinearMap) (r := e*t)
        (fun x => (motion K _).norm_map x) (fun s x => S.scale_future h.future _ s x)
        (by linarith : 0 ≤ w.im) _).trans ?_).symm
      unfold w
      rw [← mul_assoc, ← ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, ofReal_one,
        one_mul]
      rfl
    change ‖(e^m : ℝ) • S.clock.act z (motion K (e*t) _)‖ ≤ _
    rw [hm, norm_smul, Real.norm_eq_abs, abs_pow, he, one_pow, one_mul, (motion K _).norm_map]
    refine (h.gap S hρ hl (by linarith) hn m).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    refine pow_le_pow_left₀ (div_nonneg (by positivity) (by linarith)) ?_ m
    rw [div_le_iff₀ (by linarith)]
    linarith

private theorem agrees (hρ : 0 < ρ) (hl : Local G T ρ x y) {Y : E →L[ℂ] E}
    (hY : Y ∈ (G.net.alg (core (3*ρ))).commutant) (m : ℕ) :
    Agrees S.clock (Y G.vacuum) (star Y G.vacuum) ((velocity (flow h.future))^[m] x)
      ((velocity (flow h.future))^[m] y) ρ := by
  intro t ht
  have hp := (h.iterate_local S hρ (by linarith : ρ < 2*ρ) hl m).graph
  have hw := Pair.weak (Pair.shift S ((core_translate (2*ρ) t).trans
    (core_mono (by linarith : 2*ρ+|t| ≤ 3*ρ))) hp) hY
  have hc (x : E) : S.clock.act t x = (along T unit).U t x :=
    DFunLike.congr_fun (S.clock_continues t) x
  rw [hc, hc, hw, inner_conj_symm]

/-- The dilation orbit of a local vector, tested on a commutant, is its Taylor series. -/
theorem weak_series (hρ : 0 < ρ) (hl : Local G T ρ x y) {Y : E →L[ℂ] E}
    (hY : Y ∈ (G.net.alg (core (3*ρ))).commutant) (hr : |r| ≤ 1/1000) :
    ⟪Y G.vacuum, motion (standard h.future.1 h.future.2) r x⟫_ℂ =
      ∑' m : ℕ, ((r^m / m ! : ℝ) : ℂ) *
        ⟪Y G.vacuum, (velocity (flow h.future))^[m] x⟫_ℂ := by
  let u := Y G.vacuum
  let v := star Y G.vacuum
  let N := max ‖u‖ ‖v‖
  let B := max ‖x‖ ‖y‖
  let X (m : ℕ) := (velocity (flow h.future))^[m] x
  let W (m : ℕ) := (velocity (flow h.future))^[m] y
  let f (m : ℕ) (z : ℂ) : ℂ := ((r^m / m ! : ℝ) : ℂ) * glue S.clock u v (X m) (W m) z
  let D := Metric.ball (0:ℂ) (ρ/2)
  have hN : 0 ≤ N := by positivity
  have hB : 0 ≤ B := by positivity
  have hb (m : ℕ) (z : ℂ) (hz : z ∈ D) : ‖f m z‖ ≤ N*B*(3/25)^m := by
    have hz' : ‖z‖ ≤ ρ/2 := le_of_lt (by simpa [D] using hz)
    have hg := glue_bound (P := B * m ! * 40^m) (m := m) hρ (h.agrees S hρ hl hY m)
      (le_max_left _ _) (le_max_right _ _) (by positivity)
      (fun hm => by
        subst hm
        rw [Nat.factorial_zero, Nat.cast_one, pow_zero, mul_one, mul_one]
        exact le_max_left _ _)
      (fun z hi hn => (h.gap S hρ hl hi hn m).trans_eq (by rw [mul_div_assoc, mul_pow]; ring))
      (fun z hi hn => (h.gap S hρ hl.swap hi hn m).trans_eq
        (by rw [mul_div_assoc, mul_pow, max_comm ‖y‖]; ring)) hz'
    change ‖((r^m / m ! : ℝ) : ℂ) * _‖ ≤ _
    rw [norm_mul, norm_real, Real.norm_eq_abs, abs_div, abs_pow, Nat.abs_cast]
    refine (mul_le_mul_of_nonneg_left hg (by positivity)).trans ?_
    have hm : ((m ! : ℕ) : ℝ) ≠ 0 := by positivity
    have he : |r|^m / m ! * (N * (B * m ! * 40^m) * 3^m) = N*B*(120*|r|)^m := by
      rw [show (120:ℝ)*|r| = 40*3*|r| by ring, mul_pow, mul_pow]
      field_simp
    refine he.trans_le (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ m)
      (by positivity))
    linarith
  have hs : Summable fun m : ℕ => N*B*(3/25:ℝ)^m :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hd : DifferentiableOn ℂ (fun z => ∑' m, f m z) D :=
    differentiableOn_tsum_of_summable_norm hs (fun m => ((glue_diff (h.agrees S hρ hl hY m)).mono
      (Metric.ball_subset_ball (by linarith))).const_mul _) Metric.isOpen_ball hb
  let q (z : ℂ) : ℂ := ⟪u, S.clock.act z (motion (standard h.future.1 h.future.2) r x)⟫_ℂ
  let V : Set ℂ := D ∩ {z | 0 < z.im}
  have hV : IsOpen V := Metric.isOpen_ball.inter (isOpen_lt continuous_const continuous_im)
  have hqd : DifferentiableOn ℂ q V := (innerSL ℂ u).differentiable.comp_differentiableOn
    ((S.clock.upper _).hol.mono inter_subset_right)
  let z₀ : ℂ := (ρ/4 : ℝ) * I
  have hz₀ : z₀ ∈ D ∩ {z | ρ/8 < z.im} := by
    constructor
    · simp only [D, z₀, Metric.mem_ball, dist_zero_right, norm_mul, norm_real, norm_I, mul_one]
      rw [Real.norm_of_nonneg (by positivity)]
      linarith
    · change ρ/8 < z₀.im
      simp only [z₀, im_ofReal_mul, I_im, mul_one]
      linarith
  have hz₁ : z₀ ∈ V := ⟨hz₀.1, lt_trans (show (0:ℝ) < ρ/8 by positivity) hz₀.2⟩
  have he : (fun z => ∑' m, f m z) =ᶠ[𝓝 z₀] q := by
    filter_upwards [(Metric.isOpen_ball.inter (isOpen_lt continuous_const continuous_im)).mem_nhds
      hz₀] with z hz
    have hz' : ‖z‖ ≤ ρ/2 := le_of_lt (by simpa using hz.1)
    have hi : 0 ≤ z.im := le_trans (by positivity) (le_of_lt hz.2)
    have hh := ((innerSL ℂ u).hasSum (h.heated_series S hρ hl hr (le_of_lt hz.2) hz')).tsum_eq
    refine Eq.trans (tsum_congr fun m => ?_) hh
    change ((r^m / m ! : ℝ) : ℂ) * glue S.clock u v (X m) (W m) z = ⟪u, _ • S.clock.act z (X m)⟫_ℂ
    rw [glue_upper hi, ← Complex.coe_smul, inner_smul_right]
  have hu := AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
    ((hd.mono inter_subset_left).analyticOnNhd hV) (hqd.analyticOnNhd hV)
    (((convex_ball _ _).inter (convex_halfSpace_im_gt 0)).isPreconnected) hz₁ he
  have hl' : Tendsto (fun s : ℝ => (s:ℂ)*I) (𝓝[>] 0) (𝓝 0) :=
    ((continuous_ofReal.mul continuous_const).tendsto' (0:ℝ) 0 (by simp)).mono_left
      nhdsWithin_le_nhds
  have h₀ : (0:ℂ) ∈ D := by simp only [D, Metric.mem_ball, dist_self]; positivity
  have t₁ := ((hd.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds h₀)).tendsto).comp hl'
  have t₂ : Tendsto (fun s : ℝ => q ((s:ℂ)*I)) (𝓝[>] 0) (𝓝 (q 0)) := by
    refine ((innerSL ℂ u).continuous.tendsto _).comp
      (((S.clock.upper _).cont 0 (by simp)).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hl', ?_⟩))
    filter_upwards [self_mem_nhdsWithin] with s hs
    simpa using le_of_lt hs
  have hlim := tendsto_nhds_unique (t₁.congr' ?_) t₂
  · have hq0 : q 0 = ⟪u, motion (standard h.future.1 h.future.2) r x⟫_ℂ := by
      change ⟪u, S.clock.act 0 _⟫_ℂ = _
      rw [S.clock_continues.zero]
    rw [← hq0, ← hlim]
    refine tsum_congr fun m => ?_
    change _ * glue S.clock u v (X m) (W m) 0 = _
    rw [glue_upper (by simp), S.clock_continues.zero]
  · filter_upwards [self_mem_nhdsWithin, hl'.eventually (Metric.isOpen_ball.mem_nhds h₀)] with s hs hs'
    exact hu ⟨hs', by simpa using hs⟩

end Speed
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Dilation
end
