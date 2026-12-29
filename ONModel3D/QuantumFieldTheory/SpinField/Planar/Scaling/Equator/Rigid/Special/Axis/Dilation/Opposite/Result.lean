module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Dilation.Opposite.Dense
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Dilation.Opposite.Moment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Dilation.Opposite.Edge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Dilation.Opposite.Angle
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Dilation.Heater
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The modular groups of the future cone and of the past cone are inverse
to each other. On local vectors moved to the upper half-plane all iterated
velocities agree up to sign, and both groups have a one-sided bound at a
common imaginary time. The bound is linear in the height. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Dilation

open UniqueCFT.Diamond.Domain UniqueCFT.Geometry.Wedge UniqueCFT.Modular
open UniqueCFT.Modular.Inclusion (Ground StandardAt)
open Complex Filter Set
open _root_.QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Dilation.Opposite
open scoped Topology ComplexConjugate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {G : Ground E} {T : Translation E} {R : ℝ → Motion E} {ρ s r t B : ℝ} {x y : E} {z : ℂ}

/-- Vectors of smooth local pairs. -/
def Germ (G : Ground E) (T : Translation E) (x : E) : Prop :=
  ∃ ρ, 0 < ρ ∧ ∃ y, Local G T ρ x y

/-- One-sided tails of either cone, with a sign for its half-line. -/
theorem Space.tail (S : Space G T R) {K : StandardSubspace E} {e : ℝ} (he : e^2 = 1)
    (hρ : 0 < ρ) (hx : ‖x‖ ≤ B)
    (hg : ∀ t : ℝ, 0 < e*t - ρ → ∃ y, Graph K ((along T unit).U t x) y ∧ ‖y‖ ≤ B)
    (hz : 0 ≤ z.im) (hz' : ‖z‖ ≤ 2*ρ) {w : ℂ} (hw : 0 ≤ w.im) (hw' : w.im ≤ z.im/ρ/20) (n : ℕ) :
    ‖UniqueCFT.Modular.Inclusion.smooth K n w (S.clock.act z x)‖ ≤ B := by
  let q (z : ℂ) : ℂ := (z - (e*ρ : ℝ)) * ((ρ⁻¹ : ℝ) : ℂ)
  have hq : Differentiable ℂ q := by unfold q; fun_prop
  have hi (z : ℂ) : (q z).im = z.im/ρ := by
    unfold q
    rw [im_mul_ofReal, sub_im, ofReal_im, sub_zero, div_eq_mul_inv]
  have hm (z : ℂ) (h : 0 ≤ z.im) : 0 ≤ (q z).im := by rw [hi]; exact div_nonneg h hρ.le
  have hb := edge (S := K) (x := x) (B := B) S.clock (χ := fun z => angle e (q z))
    ((angle_diff e).comp hq.differentiableOn fun z hz => by
      change 0 < (q z).im
      rw [hi]
      exact div_pos hz hρ)
    ((angle_cont e).comp hq.continuous.continuousOn fun z hz => hm z hz)
    (fun z hz => angle_mem he (hm z hz)) hx (fun t => ?_) hz n
  · have hn : ‖q z‖ ≤ 3 := by
      have h₁ : |e| = 1 := by
        have h₀ : (|e|-1)*(|e|+1) = 0 := by linear_combination (sq_abs e) + he
        rcases mul_eq_zero.mp h₀ with h | h
        · linarith
        · linarith [abs_nonneg e]
      unfold q
      rw [norm_mul, norm_real, Real.norm_of_nonneg (inv_pos.mpr hρ).le, ← div_eq_mul_inv,
        div_le_iff₀ hρ]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_real, Real.norm_eq_abs, abs_mul, h₁, abs_of_pos hρ]
      linarith
    have hl := angle_lower he (hm z hz) hn
    rw [hi] at hl
    rw [smooth_norm] at hb
    exact lower ((S.clock.contract hz x).trans hx) hb (angle_mem he (hm z hz)).2 hw (hw'.trans hl)
  · rcases le_or_gt (e*t - ρ) 0 with h | h
    · left
      have hr : q t = (((t - e*ρ)*ρ⁻¹ : ℝ) : ℂ) := by unfold q; push_cast; ring
      change (angle e (q t)).im = 0
      rw [hr]
      refine angle_real he ?_
      have h₂ : e*((t-e*ρ)*ρ⁻¹) = (e*t-ρ)*ρ⁻¹ := by linear_combination (-ρ*ρ⁻¹)*he
      rw [h₂]
      exact mul_nonpos_of_nonpos_of_nonneg h (inv_pos.mpr hρ).le
    · right
      rw [show S.clock.act t x = (along T unit).U t x from
        DFunLike.congr_fun (S.clock_continues t) x]
      exact hg t h

namespace Speed

variable (h : Speed G T) (S : Space G T R)

include h S

theorem future_tail (hρ : 0 < ρ) (hg : (x,y) ∈ Pair.graph (G.net.alg (core ρ)) G.vacuum)
    (hz : 0 ≤ z.im) (hz' : ‖z‖ ≤ 2*ρ) {w : ℂ} (hw : 0 ≤ w.im) (hw' : w.im ≤ z.im/ρ/20) (n : ℕ) :
    ‖UniqueCFT.Modular.Inclusion.smooth (standard h.future.1 h.future.2) n w (S.clock.act z x)‖ ≤ max ‖x‖ ‖y‖ := by
  refine S.tail (e := 1) (by norm_num) hρ (le_max_left _ _) (fun t ht => ?_) hz hz' hw hw' n
  refine ⟨(along T unit).U t y, (Pair.graph_iff _ _).mp (Pair.shift S (core_forward ?_) hg),
    (norm_orbit _ _ _).trans_le (le_max_right _ _)⟩
  linarith

theorem past_tail (hρ : 0 < ρ) (hg : (x,y) ∈ Pair.graph (G.net.alg (core ρ)) G.vacuum)
    (hz : 0 ≤ z.im) (hz' : ‖z‖ ≤ 2*ρ) {w : ℂ} (hw : 0 ≤ w.im) (hw' : w.im ≤ z.im/ρ/20) (n : ℕ) :
    ‖UniqueCFT.Modular.Inclusion.smooth (standard h.past.1 h.past.2) n w (S.clock.act z x)‖ ≤ max ‖x‖ ‖y‖ := by
  refine S.tail (e := -1) (by norm_num) hρ (le_max_left _ _) (fun t ht => ?_) hz hz' hw hw' n
  refine ⟨(along T unit).U t y, (Pair.graph_iff _ _).mp (Pair.shift S (core_backward ?_) hg),
    (norm_orbit _ _ _).trans_le (le_max_right _ _)⟩
  linarith

omit S in
theorem past_velocity (hx : Germ G T x) : HasDerivAt (fun r => (flow h.past).U (-r) x)
    (velocity (flow h.future) x) 0 := by
  obtain ⟨ρ, hρ, y, hl⟩ := hx
  have h₁ := h.ball 1 (ρ+2) (by linarith)
  have h₂ := h.ball (-1) (ρ+2) (by linarith)
  have hf := h.forward ρ 1 (ρ+2) hρ one_pos (by linarith) x y hl h₁ h₂
  have hp := h.backward ρ 1 (ρ+2) hρ one_pos (by linarith) x y hl h₁ h₂
  have he : velocity (flow h.past) x = -velocity (flow h.future) x := by
    rw [velocity, velocity, hp.2, hf.2, smul_neg]
  have hd := velocity_deriv hp.1
  rw [he] at hd
  have hs := HasDerivAt.scomp (h := fun r : ℝ => -r) (0:ℝ) (by rw [neg_zero]; exact hd)
    (hasDerivAt_neg 0)
  rwa [smul_neg, neg_smul, one_smul, neg_neg] at hs

/-- The next vector in the iteration of the generator at the point w. -/
theorem step (hx : Germ G T x) (w : ℂ) :
    Germ G T (velocity (flow h.future) x + w • velocity (along T unit) x) := by
  obtain ⟨ρ, hρ, y, hl⟩ := hx
  exact ⟨ρ+1, by linarith, _, (h.repeated S hρ (by linarith) hl).add
    ((hl.velocity S (by linarith)).smul w)⟩

theorem germ_future (hx : Germ G T x) {w : ℂ} (hw : 0 < w.im) :
    HasDerivAt (fun r => motion (standard h.future.1 h.future.2) r (S.clock.act w x))
      (S.clock.act w (velocity (flow h.future) x + w • velocity (along T unit) x)) 0 := by
  obtain ⟨ρ, hρ, y, hl⟩ := hx
  have hm := h.mem hρ hl
  have hd := S.product_scaled hw.le (velocity_deriv hm)
    (by rw [(flow h.future).zero]; exact S.act_scaled hl.left.mem hw)
  rw [map_add, map_smul]
  refine hd.congr_of_eventuallyEq (.of_forall fun r => ?_)
  exact S.scale_act (V := (motion (standard h.future.1 h.future.2) r).toContinuousLinearMap)
    (fun x => (motion _ r).norm_map x) (fun t x => S.scale_future h.future r t x) hw.le x

theorem germ_past (hx : Germ G T x) {w : ℂ} (hw : 0 < w.im) :
    HasDerivAt (fun r => motion (standard h.past.1 h.past.2) r (S.clock.act w x))
      (-(S.clock.act w (velocity (flow h.future) x + w • velocity (along T unit) x))) 0 := by
  have hv := h.past_velocity hx
  obtain ⟨ρ, hρ, y, hl⟩ := hx
  have hd := S.product_scaled hw.le hv
    (by rw [neg_zero, (flow h.past).zero]; exact S.act_scaled hl.left.mem hw)
  have he : (fun r : ℝ => S.clock.act (Real.exp r * w) ((flow h.past).U (-r) x)) =
      fun r => motion (standard h.past.1 h.past.2) (-r) (S.clock.act w x) := by
    funext r
    exact (S.scale_act (V := (motion (standard h.past.1 h.past.2) (-r)).toContinuousLinearMap)
      (fun x => (motion _ _).norm_map x) (fun t x => S.scale_past h.past r t x) hw.le x).symm
  rw [he] at hd
  rw [map_add, map_smul]
  have hs := HasDerivAt.scomp (h := fun r : ℝ => -r) (0:ℝ) (by rw [neg_zero]; exact hd)
    (hasDerivAt_neg 0)
  simpa only [Function.comp_def, neg_neg, neg_smul, one_smul] using hs

private theorem short (hl : Local G T 1 x y) (hr : 0 ≤ r) (hr' : r < 1/20) :
    motion (standard h.future.1 h.future.2) r (S.clock.act I x) =
      motion (standard h.past.1 h.past.2) (-r) (S.clock.act I x) := by
  let next (x : E) : E := velocity (flow h.future) x + I • velocity (along T unit) x
  let v (j : ℕ) : E := S.clock.act I (next^[j] x)
  have hv (j : ℕ) : Germ G T (next^[j] x) := by
    induction j with
    | zero => exact ⟨1, one_pos, y, hl⟩
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact h.step S ih I
  have hI : 0 < (I : ℂ).im := by simp
  have h₁ : Iterates (standard h.future.1 h.future.2) v := fun j => by
    have hd := h.germ_future S (hv j) hI
    simpa only [v, Function.iterate_succ_apply'] using hd
  have h₂ : Iterates (standard h.past.1 h.past.2) fun j => (-1:ℂ)^j • v j := fun j => by
    have hd := (h.germ_past S (hv j) hI).const_smul ((-1:ℂ)^j)
    simp only [map_smul, v, Function.iterate_succ_apply']
    refine hd.congr_deriv ?_
    rw [pow_succ, mul_neg_one, neg_smul, smul_neg]
  have hn : ‖(I:ℂ)‖ ≤ 2*1 := by rw [norm_I]; norm_num
  have ht (n : ℕ) := h.future_tail S one_pos hl.graph hI.le hn (w := ((1/20:ℝ):ℂ)*I)
    (by simp) (by simp) n
  have ht' (n : ℕ) := h.past_tail S one_pos hl.graph hI.le hn (w := ((1/20:ℝ):ℂ)*I)
    (by simp) (by simp) n
  exact h₁.agree h₂ ht ht' hr hr'

/-- The two cones have inverse modular groups. -/
theorem opposite (r : ℝ) (x : E) : motion (standard h.past.1 h.past.2) (-r) x =
    motion (standard h.future.1 h.future.2) r x := by
  let F (r : ℝ) (x : E) := motion (standard h.future.1 h.future.2) r x
  let P (r : ℝ) (x : E) := motion (standard h.past.1 h.past.2) (-r) x
  have hs {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1/20) (x : E) : F r x = P r x := by
    have hc : IsClosed {z | F r z = P r z} :=
      isClosed_eq (motion _ r).continuous (motion _ (-r)).continuous
    have hd : Dense {z | ∃ x y, Local G T 1 x y ∧ z = S.clock.act I x} := by
      have hh := (S.heater_dense one_pos).dense_image (S.heater 1).continuous
        (h.local_dense S one_pos)
      refine hh.mono ?_
      rintro _ ⟨x, ⟨y,hl⟩, rfl⟩
      refine ⟨x, y, hl, ?_⟩
      change S.clock.act (UniqueCFT.Diamond.Domain.vertical 1) x = _
      simp [UniqueCFT.Diamond.Domain.vertical]
    refine closure_minimal ?_ hc (hd x)
    rintro _ ⟨x, y, hl, rfl⟩
    exact h.short S hl hr hr'
  have hf (a b : ℝ) (x : E) : F (a+b) x = F a (F b x) := motion_add _ a b x
  have hp (a b : ℝ) (x : E) : P (a+b) x = P a (P b x) := by
    change motion _ (-(a+b)) x = _
    rw [neg_add]
    exact motion_add _ (-a) (-b) x
  have hk {a : ℝ} (ha : ∀ x, F a x = P a x) (k : ℕ) (x : E) : F (k*a) x = P (k*a) x := by
    induction k generalizing x with
    | zero => simp only [Nat.cast_zero, zero_mul, F, P, neg_zero, motion_zero]
    | succ k ih => rw [Nat.cast_succ, add_mul, one_mul, hf, hp, ha, ih]
  have hn {r : ℝ} (hr : 0 ≤ r) (x : E) : F r x = P r x := by
    obtain ⟨k, hk'⟩ := exists_nat_gt (20*r)
    have hpos : (0:ℝ) < k+1 := by positivity
    have hq := hk (hs (r := r/(k+1)) (by positivity) (by rw [div_lt_iff₀ hpos]; linarith)) (k+1) x
    rwa [Nat.cast_succ, mul_div_cancel₀ _ hpos.ne'] at hq
  rcases le_total 0 r with hr | hr
  · exact (hn hr x).symm
  · have h₀ (x : E) : F 0 x = x := motion_zero _ x
    have h₀' (x : E) : P 0 x = x := by change motion _ (-0) x = x; rw [neg_zero, motion_zero]
    have hh := hn (neg_nonneg.mpr hr) (F r x)
    rw [← hf, neg_add_cancel, h₀] at hh
    have hu := congrArg (P r) hh
    rw [← hp, add_neg_cancel, h₀'] at hu
    exact hu

end Speed
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Dilation
end
