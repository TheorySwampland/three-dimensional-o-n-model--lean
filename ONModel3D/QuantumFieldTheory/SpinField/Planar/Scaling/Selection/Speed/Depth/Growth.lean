module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Prefix
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Report
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The speed at a first crossing dominates both the initial speed
and the exponentially small boundary error at that crossing. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth

open Asymptotics Filter Real
open scoped Topology

variable {w : ℕ → ℝ} {n m j : ℕ → ℕ} {ε ρ δ C K : ℝ}

theorem gain_pos (hρ : 0 < ρ) : 0 < 1 - exp (-ρ) :=
  sub_pos.mpr (exp_lt_one_iff.mpr (neg_neg_of_pos hρ))

theorem exists_lag (hρ : 0 < ρ) (K : ℝ) :
    ∃ k : ℕ, 0 < k ∧ K * exp (-ρ * k) < 1 - exp (-ρ) := by
  have ht := (tendsto_exp_neg_atTop_nhds_zero.comp
    (tendsto_natCast_atTop_atTop.const_mul_atTop hρ)).const_mul K
  rw [mul_zero] at ht
  obtain ⟨k,hk,h⟩ := ((eventually_gt_atTop (0:ℕ)).and
    (ht.eventually_lt_const (gain_pos hρ))).exists
  exact ⟨k,hk,by simpa only [Function.comp_apply,neg_mul] using h⟩

theorem first_small (hw : Meet.PositiveScale atTop w)
    {A : ℝ} (hA : 0 < A) (hK : 0 < K) (hρ : 0 < ρ) (hc : ρ*C < 1) :
    ∀ᶠ u in atTop, ∀ d : ℝ, d ≤ C * Meet.window w u →
      K * w u < A * exp (-ρ*d) := by
  have ht := hw.window_top.const_mul_atTop (sub_pos.mpr hc)
  filter_upwards [hw.pos,ht.eventually_gt_atTop (log K + 1 - log A)] with u hu ht' d hd
  rw [← log_lt_log_iff (mul_pos hK hu) (mul_pos hA (exp_pos _)),
    log_mul hK.ne' hu.ne',log_mul hA.ne' (exp_pos _).ne',log_exp]
  simp only [Meet.window] at hd ht'
  linarith only [ht',mul_le_mul_of_nonneg_left hd hρ.le]

theorem reached_top (hn : Tendsto n atTop atTop) (hm : Tendsto m atTop atTop)
    (hj : ∀ i, j i ≤ Nat.dist (n i) (m i)) :
    Tendsto (fun i => atStep (n i) (m i) (j i)) atTop atTop := by
  apply tendsto_atTop.mpr
  intro a
  filter_upwards [hn.eventually_ge_atTop a,hm.eventually_ge_atTop a] with i h₁ h₂
  exact (le_min h₁ h₂).trans (lower (hj i))

namespace Crossing

variable (h : ∀ i, Crossing w ε ρ (n i) (m i) (j i))
include h

theorem lower_cost (hε : 0 < ε) (hρ : 0 < ρ) (i : ℕ) :
    (1 - exp (-ρ)) * ε * exp (-ρ * ((Nat.dist (n i) (m i):ℝ) - j i)) ≤
      w (atStep (n i) (m i) (j i)) := by
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left (h i).high (gain_pos hρ).le).trans ((h i).share hε)

theorem prefix_zero (hw : ∀ i, 0 ≤ w i) (hz : Tendsto w atTop (𝓝 0))
    (hn : Tendsto n atTop atTop) (hm : Tendsto m atTop atTop)
    (hε : 0 < ε) (hρ : 0 < ρ) :
    Tendsto (fun i => amount w (n i) (m i) (j i)) atTop (𝓝 0) := by
  have ht := (hz.comp (reached_top hn hm (fun i => (h i).index))).div_const (1 - exp (-ρ))
  rw [zero_div] at ht
  exact squeeze_zero (fun _ => amount_nonneg hw _ _ _)
    (fun i => (le_div_iff₀' (gain_pos hρ)).mpr ((h i).share hε)) ht

theorem index_top (hw : Meet.PositiveScale atTop w)
    (hnear : ∀ k : ℕ, ∃ A > (0:ℝ), ∀ᶠ n in atTop, ∀ y, Nat.dist n y ≤ k → w y ≤ A * w n)
    (hn : Tendsto n atTop atTop) (hε : 0 < ε) (hρ : 0 < ρ) (hc : ρ*C < 1)
    (hlen : ∀ᶠ i in atTop, (Nat.dist (n i) (m i):ℝ) ≤ C * Meet.window w (n i)) :
    Tendsto j atTop atTop := by
  apply tendsto_atTop.mpr
  intro a
  obtain ⟨A,hA,hbound⟩ := hnear a
  have hs := first_small hw (mul_pos (gain_pos hρ) hε) hA hρ hc
  filter_upwards [hn.eventually hbound,hn.eventually hs,hlen] with i hb hs' hl
  by_contra! hj
  have hv := hb (atStep (n i) (m i) (j i)) ((distance (h i).index).trans_le hj.le)
  exact (hs' _ ((sub_le_self _ (Nat.cast_nonneg _)).trans hl)).not_ge
    ((lower_cost h hε hρ i).trans hv)

theorem boundary {r : ℕ → ℕ} (hw : Tendsto w atTop (𝓝 0))
    (hn : Tendsto n atTop atTop) (hm : Tendsto m atTop atTop)
    (hε : 0 < ε) (hρ : 0 < ρ) (hd : 2 * ρ ≤ δ)
    (hr : ∀ i, Nat.dist (n i) (m i) ≤ j i + r i) :
    (fun i => exp (-δ * (r i:ℝ))) =o[atTop] fun i => w (atStep (n i) (m i) (j i)) := by
  let A := (1 - exp (-ρ)) * ε
  have hA : 0 < A := mul_pos (gain_pos hρ) hε
  have ht := hw.comp (reached_top hn hm (fun i => (h i).index))
  apply IsLittleO.of_bound
  intro c hc
  filter_upwards [ht.eventually_le_const (mul_pos hc (pow_pos hA 2))] with i hi
  let e := exp (-ρ * ((Nat.dist (n i) (m i):ℝ) - j i))
  have he : 0 < e := exp_pos _
  have hl : A * e ≤ w (atStep (n i) (m i) (j i)) := lower_cost h hε hρ i
  have hm' := (Nat.cast_le (α := ℝ)).mpr (hr i)
  rw [Nat.cast_add] at hm'
  have hsq : exp (-δ * (r i : ℝ)) ≤ e^2 := by
    unfold e
    rw [sq,← exp_add,exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg (r i) : (0:ℝ) ≤ r i),
      mul_le_mul_of_nonneg_left hm' hρ.le]
  have hec : e ≤ c * A := by
    apply le_of_mul_le_mul_left _ hA
    exact (hl.trans hi).trans_eq (by ring)
  rw [Real.norm_of_nonneg (exp_pos _).le, Real.norm_of_nonneg ((mul_pos hA he).le.trans hl)]
  refine hsq.trans ?_
  rw [sq]
  exact (mul_le_mul_of_nonneg_right hec he.le).trans
    ((mul_assoc c A e).le.trans (mul_le_mul_of_nonneg_left hl hc.le))

end Crossing

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth
end
