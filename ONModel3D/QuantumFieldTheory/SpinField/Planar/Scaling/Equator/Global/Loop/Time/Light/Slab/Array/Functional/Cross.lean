module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Array.Functional.Basic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Rate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Signal
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Extrapolate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Two successive spatial extrapolations for a general time filter -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab

open Frequency Polynomial

namespace Cancellation

variable {m H : ℕ} {p : (ℤ → ℂ) →ₗ[ℂ] ℂ}

private theorem polynomial_track (hc : Cancellation m H p) {B q : ℝ} {f : ℤ → ℤ → ℂ}
    (hB : 0 ≤ B) (hq₀ : 0 ≤ q) (hq : q ≤ 1/2)
    (h : ∀ j : ℤ, j.natAbs ≤ 100*m → Samples (2*m) B q (fun k => f k j)) :
    ∃ Q : Polynomial ℂ, Q.natDegree ≤ m ∧
      ∀ k : ℕ, k ≤ 2*m → ‖p (f k) - Q.eval (k:ℂ)‖ ≤ Real.exp (310*m)*(2*B*q^(m+1)) := by
  have hp (j : ℤ) : ∃ P : Polynomial ℂ, P.natDegree ≤ m ∧
      (j.natAbs ≤ 100*m → ∀ k : ℤ, k.natAbs ≤ 2*m →
        ‖f k j - P.eval (k:ℂ)‖ ≤ 2*B*q^(m+1)) := by
    by_cases hj : j.natAbs ≤ 100*m
    · obtain ⟨P,hP,herr⟩ := (h j hj).approximate hq₀ hq m
      exact ⟨P,hP,fun _ => herr⟩
    · exact ⟨0,by simp,fun h' => (hj h').elim⟩
  choose P hP herr using hp
  obtain ⟨Q,hQ,hval⟩ := hc.signed_polynomial_row P hP
  refine ⟨Q,hQ,fun k hk => ?_⟩
  rw [hval, ← map_sub]
  refine hc.bound _ _ (by positivity) fun j hj => ?_
  simpa only [Int.cast_natCast, Pi.sub_apply] using
    herr j hj (k:ℤ) (by rwa [Int.natAbs_natCast])

/-- A tilted interval extrapolates one filtered row back to zero. -/
theorem cross (hc : Cancellation m H p) {B q C : ℝ} {f : ℤ → ℤ → ℂ}
    (hB : 0 ≤ B) (hq₀ : 0 ≤ q) (hq : q ≤ 1/2)
    (h : ∀ j : ℤ, j.natAbs ≤ 100*m → Samples (2*m) B q (fun k => f k j))
    (hC : Real.exp (310*m)*(2*B*q^(m+1)) ≤ C) (h₀ : 0 ≤ C)
    (hs : ∀ k : ℕ, m ≤ k → k ≤ 2*m → ‖p (f k)‖ ≤ C) :
    ‖p (f 0)‖ ≤ 3^(2*m+2)*C := by
  obtain ⟨Q,hQ,herr⟩ := polynomial_track hc hB hq₀ hq h
  have hq' : ‖Q.eval 0‖ ≤ 3^(m+m+1)*(2*C) := by
    apply Equator.Global.Loop.Time.Light.Slab.polynomial_origin Q 1 m m hQ (by positivity)
    intro j hj hj'
    have he := (herr j (by omega)).trans hC
    rw [one_mul, two_mul]
    rw [norm_sub_rev] at he
    exact (norm_le_norm_sub_add _ (p (f j))).trans (add_le_add he (hs j hj (by omega)))
  have e := (herr 0 (Nat.zero_le _)).trans hC
  rw [Nat.cast_zero, Nat.cast_zero] at e
  refine (norm_le_norm_sub_add _ (Q.eval 0)).trans ((add_le_add e hq').trans ?_)
  rw [show 2*m+2 = m+m+1+1 by omega, pow_succ (3:ℝ) (m+m+1)]
  have hh : C ≤ 3^(m+m+1)*C :=
    le_mul_of_one_le_left h₀ (one_le_pow₀ (by norm_num))
  linarith only [hh]

private theorem residual_bound (hm : 0 < m) :
    Real.exp (310*m)*(2*Real.exp m*fraction^(m+1)) ≤ Real.exp (-3600*m) := by
  have h₁ : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m from hm)
  have h₂ : 2 ≤ Real.exp m := by linarith only [h₁, Real.add_one_le_exp m]
  calc
    _ ≤ Real.exp (310*m)*(Real.exp m*Real.exp m*fraction^(m+1)) := by
      gcongr
      exact pow_nonneg fraction_pos.le _
    _ ≤ _ := by
      unfold fraction
      rw [← Real.exp_add, ← Real.exp_natCast_mul, ← Real.exp_add, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      push_cast
      linarith only [h₁]

private theorem extrapolate_bound (hm : 0 < m) : (3 : ℝ)^(2*m+2) ≤ Real.exp (8*m) := by
  have h : (3 : ℝ) ≤ Real.exp 2 := by linarith only [Real.add_one_le_exp 2]
  refine (pow_le_pow_left₀ (by norm_num) h (2*m+2)).trans ?_
  rw [← Real.exp_natCast_mul]
  apply Real.exp_le_exp.mpr
  have h₁ : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m from hm)
  push_cast
  linarith only [h₁]

/-- Two independent tilted intervals preserve the analytic smallness of
the time filter when extrapolating the spatial coordinates to zero. -/
theorem double_cross (hc : Cancellation m H p) (hm : 0 < m) (F : ℤ → ℤ → ℤ → ℂ)
    (hx : ∀ j : ℤ, j.natAbs ≤ 100*m →
      Samples (2*m) (Real.exp m) fraction (fun k => F k 0 j))
    (hy : ∀ k : ℕ, m ≤ k → k ≤ 2*m →
      ∀ j : ℤ, j.natAbs ≤ 100*m → Samples (2*m) (Real.exp m) fraction (fun l => F k l j))
    (ht : ∀ k : ℕ, m ≤ k → k ≤ 2*m → ∀ l : ℕ, m ≤ l → l ≤ 2*m →
      Samples (100*m) (Real.exp m) (Real.exp (-(4000*(H : ℝ)))) (F k l)) :
    ‖p (F 0 0)‖ ≤ Real.exp (-3580*m) := by
  let C := Real.exp (-3600*m)
  have hC : 0 ≤ C := (Real.exp_pos _).le
  have hres : Real.exp (310*m)*(2*Real.exp m*fraction^(m+1)) ≤ C := residual_bound hm
  have h := hc.cross (f := fun k => F k 0) (Real.exp_pos _).le fraction_pos.le fraction_le hx
    (hres.trans (le_mul_of_one_le_left hC (one_le_pow₀ (by norm_num)))) (by positivity)
    (fun k hk hk' => hc.cross (Real.exp_pos _).le fraction_pos.le fraction_le (hy k hk hk')
      hres hC fun l hl hl' => hc.analytic _ (ht k hk hk' l hl hl'))
  refine h.trans ?_
  have he := extrapolate_bound hm
  calc
    _ ≤ Real.exp (8*m)*(Real.exp (8*m)*C) := by gcongr
    _ ≤ _ := by
      rw [show C = Real.exp (-3600*m) by rfl, ← Real.exp_add, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith only [Nat.cast_nonneg (α := ℝ) m])

private theorem signed_weight (hm : 8*(mass+1) ≤ (m : ℝ)) :
    weight m ≤ Real.exp (310*m) := by
  have h : 8*(mass+1) ≤ Real.exp m :=
    (hm.trans (le_add_of_nonneg_right zero_le_one)).trans (Real.add_one_le_exp m)
  refine (mul_le_mul_of_nonneg_right h (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add]
  exact le_of_eq (congrArg Real.exp (by ring))

/-- The original odd or even filter is a cancellation functional at the
base sampling radius. -/
theorem signed (odd : Bool) (m : ℕ) (hm : 8*(mass+1) ≤ (m : ℝ)) :
    Cancellation m 1 (signedMap odd m) := by
  have hm₀ : 0 < m := by
    have h : (0 : ℝ) < m := by linarith only [mass_pos, hm]
    exact_mod_cast h
  have hw := signed_weight hm
  constructor
  · intro f B hB hf
    exact (signed_le odd m f hf).trans (mul_le_mul_of_nonneg_right hw hB)
  · intro f hf
    have hf' : Samples (100*m) (Real.exp m) fraction f := by
      simpa only [fraction, Nat.cast_one, mul_one] using hf
    exact (hf'.cancel fraction_pos.le fraction_le odd).trans
      ((mul_le_mul_of_nonneg_right hw
        (mul_nonneg (by positivity) (pow_nonneg fraction_pos.le _))).trans (residual_bound hm₀))

end Cancellation

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab
end
