module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Tail.Chart.Geometry
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Uniform quadratic comparison of the actual moving length with
the radial weight, including the inverse comparison at infinity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Lattice

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point radius)
open Equator.Quiet.Profile.Insertion (Frame cut cut_mem cut_zero)
open Critical Motion
open scoped Topology

open Diagonal (active_radius duration time_inside)

variable {u : Ultrafilter ℕ} {P : LengthPair} {F : ℕ → Frame} {w : ℕ → Window}
    {a τ σ : ℕ → ℝ} {t s ε n h d C H R T : ℝ} {x y : Point 2}

variable {v K : ℝ}

def stretch (K : ℝ) := 1+K+K^2

def lengthCost (K : ℝ) := 8*K^2*(stretch K)^2

theorem lengthCost_one (hk : 1 ≤ K) : 1 ≤ lengthCost K := by
  have he := one_le_pow₀ hk (n := 2)
  have hp : 1 ≤ stretch K := by unfold stretch; linarith only [hk,he]
  exact one_le_mul_of_one_le_of_one_le (by linarith only [he]) (one_le_pow₀ hp)

theorem quadratic_lower (x : Point 2) : ‖x‖^2 ≤ 4*quadratic x := by
  rw [quadratic,mul_div_cancel₀ _ (by norm_num : (4:ℝ) ≠ 0)]
  exact pow_le_pow_left₀ (norm_nonneg _) (Collision.norm_le_radius x) _

theorem Units.chord (h : Units t s x v K) (p : Point 2) :
    (1+‖p‖)^2 ≤ 8*K*D s p ∧ D s p ≤ K*(1+‖p‖)^2 := by
  have hk := h.one
  have hs := h.positive
  have he : 1 ≤ K*s := (inv_le_iff_one_le_mul₀ hs).mp h.inverse
  have hp := quadratic_nonneg p
  have hr : 0 ≤ K := zero_le_one.trans hk
  simp only [D,Q]
  constructor
  · linarith only [hk,mul_le_mul_of_nonneg_right he hp,quadratic_lower p,
      sq_nonneg (‖p‖-1)]
  have hq := mul_le_mul h.curvature (quadratic_norm p) hp hr
  linarith only [hk,hq,mul_nonneg hr (norm_nonneg p)]

theorem Units.moving (h : Units t s x v K) (y : Point 2) :
    let q := (exp t * U s x v)⁻¹ • y + v • x
    1+‖q‖ ≤ stretch K * (1+‖y‖) ∧ 1+‖y‖ ≤ stretch K * (1+‖q‖) := by
  let j := exp t * U s x v
  have hj := mul_pos (exp_pos t) (U_pos h.positive.le x v)
  have hk := zero_lt_one.trans_le h.one
  have hx : ‖v • x‖ ≤ K := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg h.time.1]
    exact (mul_le_of_le_one_left (norm_nonneg x) h.time.2).trans h.center
  intro q
  have he : ‖q‖ ≤ K*‖y‖+K := by
    refine (norm_add_le _ _).trans (add_le_add ?_ hx)
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hj)]
    exact mul_le_mul_of_nonneg_right h.small (norm_nonneg _)
  have ha : ‖y‖ ≤ K*(‖q‖+K) := by
    have eq : y = j • (q-v • x) := by
      unfold q j
      rw [add_sub_cancel_right,smul_inv_smul₀ hj.ne']
    conv_lhs => rw [eq,norm_smul,Real.norm_eq_abs,abs_of_pos hj]
    exact mul_le_mul h.scale ((norm_sub_le _ _).trans (add_le_add le_rfl hx))
      (norm_nonneg _) hk.le
  unfold stretch
  constructor
  · linarith only [he,norm_nonneg y,sq_nonneg K,mul_nonneg (sq_nonneg K) (norm_nonneg y)]
  · linarith only [ha,norm_nonneg q,hk,mul_nonneg (sq_nonneg K) (norm_nonneg q)]

theorem Units.length (h : Units t s x v K) (y : Point 2) :
    (1+‖y‖)^2 ≤ lengthCost K * exp (lengthLog t s x v y) ∧
    exp (lengthLog t s x v y) ≤ lengthCost K * (1+‖y‖)^2 := by
  let j := exp t * U s x v
  let q := j⁻¹ • y + v • x
  have hj : 0 < j := mul_pos (exp_pos t) (U_pos h.positive.le x v)
  have hk := zero_lt_one.trans_le h.one
  have hc := D_pos h.positive.le q
  have he : 1 ≤ K*j := (inv_le_iff_one_le_mul₀ hj).mp h.small
  rw [lengthLog,exp_add,exp_add,exp_log (U_pos h.positive.le ..),exp_log hc]
  obtain ⟨h₁,h₂⟩ := h.moving y
  obtain ⟨h₃,h₄⟩ := h.chord q
  constructor
  · refine (pow_le_pow_left₀ (by positivity) h₂ 2).trans ?_
    rw [mul_pow]
    refine (mul_le_mul_of_nonneg_left h₃ (sq_nonneg _)).trans ?_
    unfold lengthCost
    have ha := mul_le_mul_of_nonneg_right he (show 0 ≤ 8*K*D s q*(stretch K)^2 by positivity)
    change (stretch K)^2 * (8*K*D s q) ≤ 8*K^2*(stretch K)^2 * (j*D s q)
    linarith only [ha]
  have hb := pow_le_pow_left₀ (by positivity) h₁ 2
  rw [mul_pow] at hb
  refine (mul_le_mul h.scale (h₄.trans (mul_le_mul_of_nonneg_left hb hk.le)) hc.le hk.le).trans ?_
  unfold lengthCost
  linarith only [show 0 ≤ K^2*(stretch K)^2*(1+‖y‖)^2 by positivity]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Lattice
end
