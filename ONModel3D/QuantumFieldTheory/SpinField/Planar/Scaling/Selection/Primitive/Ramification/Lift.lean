module

public import Mathlib.RingTheory.Henselian
public import Mathlib.Algebra.Polynomial.Div
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! If a root has derivative t^k times a unit, perturbations of
order 2k+1 can be corrected by a term divisible by t^(k+1).
The transformed equation is contractive in the adic topology. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Ramification

open Polynomial

variable {R : Type} [CommRing R] {I : Ideal R} [IsAdicComplete I R]
    {t : R}

theorem adic_fixed (ht : t ∈ I) (c : R) (p : Polynomial R) :
    ∃ z : R, z = c + t * p.eval z := by
  let u (n : ℕ) : R := Nat.recOn n (0:R) (fun _ z => c + t * p.eval z)
  have hs (n) : u (n+1) = c + t * p.eval (u n) := rfl
  have step {a b : R} {m : ℕ} (h : a ≡ b [SMOD I^m]) :
      c + t * p.eval a ≡ c + t * p.eval b [SMOD I^(m+1)] := by
    rw [SModEq.sub_mem,add_sub_add_left_eq_sub,← mul_sub,pow_succ']
    exact Ideal.mul_mem_mul ht (SModEq.sub_mem.mp (h.eval p))
  have hc (m n : ℕ) (h : m ≤ n) : u m ≡ u n [SMOD (I^m • ⊤ : Ideal R)] := by
    rw [← Ideal.one_eq_top,Ideal.smul_eq_mul,mul_one]
    induction m generalizing n with
    | zero => simp [SModEq.sub_mem]
    | succ m ih =>
      cases n with
      | zero => exact False.elim (Nat.not_succ_le_zero _ h)
      | succ n =>
        rw [hs,hs]
        exact step (ih n (Nat.le_of_succ_le_succ h))
  obtain ⟨z,hz⟩ := IsPrecomplete.prec' u (hc _ _)
  refine ⟨z,(IsHausdorff.eq_iff_smodEq (I := I)).mpr ?_⟩
  intro n
  cases n with
  | zero => simp [SModEq.sub_mem]
  | succ n =>
    refine (hz (n+1)).symm.trans ?_
    have hn := hz n
    rw [← Ideal.one_eq_top,Ideal.smul_eq_mul,mul_one] at hn ⊢
    rw [hs]
    exact step hn

omit [IsAdicComplete I R] in
private theorem expansion (f : Polynomial R) (a : R) :
    ∃ q : Polynomial R, ∀ z : R, f.eval (a+z) =
      f.eval a + f.derivative.eval a * z + z^2 * q.eval z := by
  have hd : X^2 ∣ taylor a f - (C (f.eval a) + C (f.derivative.eval a) * X) := by
    apply X_pow_dvd_iff.mpr
    intro n hn
    have : n = 0 ∨ n = 1 := by omega
    rcases this with rfl|rfl <;> simp [taylor_coeff_zero,taylor_coeff_one]
  obtain ⟨q,hq⟩ := hd
  refine ⟨q,fun z => ?_⟩
  rw [add_comm,← taylor_eval,sub_eq_iff_eq_add'.mp hq]
  simp only [eval_add,eval_C,eval_mul,eval_X,eval_pow]

theorem lift_root (ht : t ∈ I) (f : Polynomial R) (a : R) (k : ℕ)
    (hc : t^(2*k+1) ∣ f.eval a)
    (hd : ∃ u : Rˣ, f.derivative.eval a = t^k * u) :
    ∃ b, f.eval b = 0 ∧ t^(k+1) ∣ b-a := by
  obtain ⟨u,hu⟩ := hd
  obtain ⟨c,hc⟩ := hc
  obtain ⟨q,hq⟩ := expansion f a
  let p : Polynomial R := -C (↑u⁻¹:R) * X^2 * q.comp (C (t^(k+1)) * X)
  obtain ⟨z,hz⟩ := adic_fixed ht (-(↑u⁻¹:R)*c) p
  have he : (u:R)*z = -c - t*(z^2*q.eval (t^(k+1)*z)) := by
    have h := congrArg ((u:R) * ·) hz
    simp only [p,eval_mul,eval_neg,eval_C,eval_pow,eval_X,eval_comp] at h
    rw [h]
    linear_combination (-c - t*z^2*q.eval (t^(k+1)*z)) * u.mul_inv
  refine ⟨a+t^(k+1)*z,?_,by rw [add_sub_cancel_left]; exact dvd_mul_right _ _⟩
  rw [hq,hu,hc]
  calc
    _ = t^(2*k+1) * (c + (u:R)*z + t*(z^2*q.eval (t^(k+1)*z))) := by ring
    _ = 0 := by rw [he]; ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Ramification
