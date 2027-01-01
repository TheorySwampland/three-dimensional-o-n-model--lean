module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Tail.Chart.Geometry
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A global Lipschitz estimate in logarithmic coordinates. The
quadratic denominator absorbs the growth of its own derivative. -/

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

theorem displaced_chord (h : Units t s x v K) (y q : Point 2) :
    D s (y+q) ≤ D s y * (1+K*‖q‖)^2 := by
  let a := s * quadratic y
  let r := K * ‖q‖
  have hk := zero_lt_one.trans_le h.one
  have ha : 0 ≤ a := mul_nonneg h.positive.le (quadratic_nonneg _)
  have hr : 0 ≤ r := mul_nonneg hk.le (norm_nonneg _)
  have hb : s * quadratic q ≤ r^2 := by
    rw [show r^2 = K^2 * ‖q‖^2 from mul_pow ..]
    have he : s ≤ K^2 := h.curvature.trans
      (by rw [sq]; exact le_mul_of_one_le_right hk.le h.one)
    exact mul_le_mul he (quadratic_norm q) (quadratic_nonneg _) (sq_nonneg _)
  have hc : (s*((y ⬝ᵥ q)/2))^2 ≤ ((1+a)*r)^2 := by
    calc
      _ ≤ 4*a*(s*quadratic q) := by
        unfold a
        linarith only [mul_le_mul_of_nonneg_left (square_pair y q) (sq_nonneg s)]
      _ ≤ 4*a*r^2 := mul_le_mul_of_nonneg_left hb (by positivity)
      _ ≤ _ := by linarith only [mul_nonneg (sq_nonneg (a-1)) (sq_nonneg r)]
  have he : s*((y ⬝ᵥ q)/2) ≤ (1+a)*r := le_of_sq_le_sq hc (by positivity)
  simp only [D,Q,quadratic_add]
  change 1 + s * (quadratic y + (y ⬝ᵥ q)/2 + quadratic q) ≤ (1+a) * (1+r)^2
  have h₀ : s * quadratic y = a := rfl
  linarith only [he,hb,h₀,mul_nonneg ha (sq_nonneg r),mul_nonneg (add_nonneg zero_le_one ha) hr]

theorem log_chord (h : Units t s x v K) (y q : Point 2) :
    log (D s (y+q)) - log (D s y) ≤ 2*K*‖q‖ := by
  have hk := zero_lt_one.trans_le h.one
  have hp : 0 < 1+K*‖q‖ := by positivity
  have he := log_le_log (D_pos h.positive.le _) (displaced_chord h y q)
  rw [log_mul (D_pos h.positive.le y).ne' (pow_pos hp _).ne',log_pow] at he
  push_cast at he
  linarith only [he,log_le_sub_one_of_pos hp]

theorem Units.log_move (h : Units t s x v K) (y z : Point 2) :
    lengthLog t s x v y - lengthLog t s x v z ≤ 2*K^2 * dist y z := by
  let a := (exp t * U s x v)⁻¹
  have ha : 0 < a := inv_pos.mpr (mul_pos (exp_pos t) (U_pos h.positive.le x v))
  have hk := zero_lt_one.trans_le h.one
  have he := log_chord h (a • z + v • x) (a • (y-z))
  rw [add_right_comm,← smul_add,add_sub_cancel,norm_smul,Real.norm_eq_abs,abs_of_pos ha] at he
  rw [lengthLog,lengthLog,add_sub_add_left_eq_sub,dist_eq_norm]
  refine he.trans ?_
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h.small
    (norm_nonneg (y-z))) (by positivity : 0 ≤ 2*K)).trans_eq (by ring)

theorem Units.log_lipschitz (h : Units t s x v K) (y z : Point 2) :
    |lengthLog t s x v y - lengthLog t s x v z| ≤ 2*K^2 * dist y z := by
  have he := h.log_move z y
  rw [dist_comm] at he
  exact abs_sub_le_iff.mpr ⟨h.log_move y z,he⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Lattice
end
