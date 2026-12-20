module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Tactic.Ring

/-! The first variation at a cluster of n+2 zero roots by monic
division, continuity/cone-heat.md, lines 72–87. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.LeeYang

open Polynomial

def clusterBase (n : ℕ) (h : ℝ[X]) : ℝ[X] := X^(n+2) * h

def clusterWeight (h : ℝ[X]) : ℝ[X] := X^2 * h^2

def clusterQuotient (n : ℕ) (h : ℝ[X]) : ℝ[X] :=
  C (n+2 : ℝ) * X * h^2 + X^2 * h * h.derivative

theorem cluster_base (n : ℕ) (h : ℝ[X]) :
    clusterWeight h * (clusterBase n h).derivative =
      clusterQuotient n h * clusterBase n h := by
  unfold clusterWeight clusterBase clusterQuotient
  rw [derivative_mul, derivative_X_pow, show n + 2 - 1 = n + 1 by omega]
  push_cast
  ring

private theorem cluster_expand (n : ℕ) (h u : ℝ[X]) :
    clusterWeight h * (X^n * u).derivative - clusterQuotient n h * (X^n * u) =
      X^(n+1) * h * (-2 * h * u + X * (h * u.derivative - h.derivative * u)) := by
  unfold clusterWeight clusterQuotient
  rw [derivative_mul]
  cases n with
  | zero =>
    simp only [pow_zero, derivative_one, Nat.cast_zero, zero_add, map_ofNat]
    ring
  | succ n =>
    rw [derivative_X_pow_succ]
    simp only [Nat.cast_succ, map_add, map_one, map_ofNat]
    ring

theorem cluster_remainder (n : ℕ) {h : ℝ[X]} (hh : h.Monic)
    (dq : ℝ[X]) (hd : X^n ∣ dq) :
    (clusterWeight h * dq.derivative - clusterQuotient n h * dq) %ₘ clusterBase n h =
      C (-2 * h.eval 0 * dq.coeff n) * X^(n+1) * h := by
  obtain ⟨u,rfl⟩ := hd
  let r := -2 * h * u + X * (h * u.derivative - h.derivative * u)
  have he : r.eval 0 = -2 * h.eval 0 * (X^n * u).coeff n := by
    have hu : (X^n * u).coeff n = u.eval 0 := by
      simpa only [zero_add, coeff_zero_eq_eval_zero] using coeff_X_pow_mul u n 0
    simp [r, hu]
  have hr := modByMonic_add_div r X
  rw [modByMonic_X, he] at hr
  have hm : (clusterBase n h).Monic := (monic_X_pow _).mul hh
  rw [cluster_expand]
  refine (div_modByMonic_unique (r /ₘ X) _ hm ⟨?_, ?_⟩).2
  · change _ = X^(n+1) * h * r
    conv_rhs => rw [← hr]
    unfold clusterBase
    ring
  · apply degree_lt_degree
    rw [mul_assoc]
    refine lt_of_le_of_lt (natDegree_C_mul_le _ _) ?_
    rw [clusterBase, natDegree_X_pow_mul _ hh.ne_zero, natDegree_X_pow_mul _ hh.ne_zero]
    omega

theorem cluster_coeff (n : ℕ) {h : ℝ[X]} (hh : h.Monic) (dq : ℝ[X]) (hd : X^n ∣ dq) :
    ((clusterWeight h * dq.derivative - clusterQuotient n h * dq) %ₘ clusterBase n h).coeff
        (n+1+h.natDegree) = -2 * h.eval 0 * dq.coeff n := by
  rw [cluster_remainder n hh dq hd, mul_assoc, coeff_C_mul, Nat.add_comm (n+1),
    coeff_X_pow_mul, hh.coeff_natDegree, mul_one]

end QFTModel.ONModel3D.StatisticalMechanics.LeeYang
end
end
