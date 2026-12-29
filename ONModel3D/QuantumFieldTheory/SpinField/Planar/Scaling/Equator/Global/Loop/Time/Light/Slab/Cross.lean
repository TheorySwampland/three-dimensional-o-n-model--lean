module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Grid
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Extrapolate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Two successive tilted estimates for coincident time samples -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab

open Frequency Polynomial

variable {m : ℕ} {B q C : ℝ} {f : ℤ → ℤ → ℂ}

private theorem polynomial_track (odd : Bool) (hq₀ : 0 ≤ q) (hq : q ≤ 1/2)
    (h : ∀ j : ℤ, j.natAbs ≤ 100*m → Samples (2*m) B q (fun k => f k j)) :
    ∃ Q : Polynomial ℂ, Q.natDegree ≤ m ∧
      ∀ k : ℕ, k ≤ 2*m → ‖signed odd m (f k) - Q.eval (k:ℂ)‖ ≤ weight m * (2*B*q^(m+1)) := by
  have hp (j : ℤ) : ∃ P : Polynomial ℂ, P.natDegree ≤ m ∧
      (j.natAbs ≤ 100*m → ∀ k : ℤ, k.natAbs ≤ 2*m →
        ‖f k j - P.eval (k:ℂ)‖ ≤ 2*B*q^(m+1)) := by
    by_cases hj : j.natAbs ≤ 100*m
    · obtain ⟨P,hP,herr⟩ := (h j hj).approximate hq₀ hq m
      exact ⟨P,hP,fun _ => herr⟩
    · exact ⟨0,by simp,fun h' => (hj h').elim⟩
  choose P hP herr using hp
  obtain ⟨Q,hQ,hval⟩ := signed_polynomial_row odd m P hP
  refine ⟨Q,hQ,fun k hk => ?_⟩
  rw [hval, ← signed_sub]
  refine signed_le odd m _ fun j hj => ?_
  simpa only [Int.cast_natCast, Pi.sub_apply] using
    herr j hj (k:ℤ) (by rwa [Int.natAbs_natCast])

/-- Extrapolate the signed time experiment through one tilted slab. -/
theorem cross (odd : Bool) (hq₀ : 0 ≤ q) (hq : q ≤ 1/2)
    (h : ∀ j : ℤ, j.natAbs ≤ 100*m → Samples (2*m) B q (fun k => f k j))
    (hC : weight m * (2*B*q^(m+1)) ≤ C) (h₀ : 0 ≤ C)
    (hs : ∀ k : ℕ, m ≤ k → k ≤ 2*m → ‖signed odd m (f k)‖ ≤ C) :
    ‖signed odd m (f 0)‖ ≤ 3^(2*m+2)*C := by
  obtain ⟨Q,hQ,herr⟩ := polynomial_track odd hq₀ hq h
  have hq' : ‖Q.eval 0‖ ≤ 3^(m+m+1)*(2*C) := by
    apply Equator.Global.Loop.Time.Light.Slab.polynomial_origin Q 1 m m hQ (by positivity)
    intro j hj hj'
    have he := (herr j (by omega)).trans hC
    rw [one_mul, two_mul]
    rw [norm_sub_rev] at he
    exact (norm_le_norm_sub_add _ (signed odd m (f j))).trans
      (add_le_add he (hs j hj (by omega)))
  have e := (herr 0 (Nat.zero_le _)).trans hC
  rw [Nat.cast_zero, Nat.cast_zero] at e
  refine (norm_le_norm_sub_add _ (Q.eval 0)).trans ((add_le_add e hq').trans ?_)
  rw [show 2*m+2 = m+m+1+1 by omega, pow_succ (3:ℝ) (m+m+1)]
  have hh : C ≤ 3^(m+m+1)*C :=
    le_mul_of_one_le_left h₀ (one_le_pow₀ (by norm_num))
  linarith only [hh]

/-- The two tilted directions are used separately. No joint analytic
continuation in the two spatial offsets is required. -/
theorem double_cross (odd : Bool) (F : ℤ → ℤ → ℤ → ℂ)
    (hB : 0 ≤ B) (hq₀ : 0 ≤ q) (hq : q ≤ 1/2)
    (hx : ∀ j : ℤ, j.natAbs ≤ 100*m → Samples (2*m) B q (fun k => F k 0 j))
    (hy : ∀ k : ℕ, m ≤ k → k ≤ 2*m →
      ∀ j : ℤ, j.natAbs ≤ 100*m → Samples (2*m) B q (fun l => F k l j))
    (ht : ∀ k : ℕ, m ≤ k → k ≤ 2*m →
      ∀ l : ℕ, m ≤ l → l ≤ 2*m → Samples (100*m) B q (F k l)) :
    ‖signed odd m (F 0 0)‖ ≤
      3^(2*m+2) * (3^(2*m+2) * (weight m * (2*B*q^(m+1)))) := by
  have h₀ := weight_pos m
  have hC : 0 ≤ weight m * (2*B*q^(m+1)) := by positivity
  refine cross (f := fun k => F k 0) odd hq₀ hq hx
    (le_mul_of_one_le_left hC (one_le_pow₀ (by norm_num))) (by positivity) ?_
  intro k hk hk'
  refine cross (f := F k) odd hq₀ hq (hy k hk hk') le_rfl hC ?_
  exact fun l hl hl' => (ht k hk hk' l hl hl').cancel hq₀ hq odd

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab
end
