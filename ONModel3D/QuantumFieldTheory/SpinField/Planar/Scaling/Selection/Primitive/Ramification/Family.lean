module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Primitive.Ramification.Lift
import Mathlib.Tactic.LinearCombination

/-! An adic perturbation preserves distinctness of a finite family of
simple generic roots. A collision would force a root difference, hence
the corresponding derivative, to vanish to one order too many. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Ramification

open Polynomial IsLocalRing

variable {R : Type} [CommRing R]

theorem map_difference {S : Type} [CommRing S] {v w : S →+* R}
    {d : R} (hc : ∀ a, d ∣ v a - w a) (p : Polynomial S) (x : R) :
    d ∣ (p.map v).eval x - (p.map w).eval x := by
  let J := Ideal.span ({d} : Set R)
  have he : (Ideal.Quotient.mk J).comp v = (Ideal.Quotient.mk J).comp w :=
    RingHom.ext fun a => Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr (hc a))
  rw [← Ideal.mem_span_singleton,← Ideal.Quotient.eq,eval_map,eval_map,
    hom_eval₂,hom_eval₂,he]

variable [IsDomain R]

theorem derivative_divides {f : Polynomial R} {a b : R} (ha : f.eval a = 0)
    (hb : f.eval b = 0) (hne : b ≠ a) : b-a ∣ f.derivative.eval a := by
  obtain ⟨c,hc⟩ := f.exists_mul_sq_add_linear_part_eq_eval_add a (b-a)
  rw [add_sub_cancel,ha,hb,add_zero] at hc
  refine ⟨-c,?_⟩
  apply mul_right_cancel₀ (sub_ne_zero.mpr hne)
  linear_combination hc

variable [IsLocalRing R] [IsAdicComplete (maximalIdeal R) R] {t : R} {κ : Type}

theorem lift_family (ht : t ∈ maximalIdeal R) (hne : t ≠ 0)
    (p q : Polynomial R) (r : κ → R) (hr : Function.Injective r)
    (hp : ∀ i, p.eval (r i) = 0)
    (k : κ → ℕ) (hd : ∀ i, ∃ u : Rˣ, p.derivative.eval (r i) = t^(k i) * u)
    (M : ℕ) (hM : ∀ i, 2*k i + 1 ≤ M)
    (hc : ∀ x, t^M ∣ q.eval x - p.eval x)
    (hd' : ∀ x, t^M ∣ q.derivative.eval x - p.derivative.eval x) :
    ∃ z : κ → R, Function.Injective z ∧ ∀ i, q.eval (z i) = 0 := by
  have hl (i) : ∃ b, q.eval b = 0 ∧ t^(k i+1) ∣ b-r i := by
    have hm := hM i
    refine lift_root ht q (r i) (k i) ?_ ?_
    · have h := hc (r i)
      rw [hp,sub_zero] at h
      exact (pow_dvd_pow _ hm).trans h
    obtain ⟨u,hu⟩ := hd i
    obtain ⟨c,hc⟩ := (pow_dvd_pow t (show k i + 1 ≤ M by omega)).trans (hd' (r i))
    have hw : IsUnit ((u:R)+t*c) := by
      by_contra hn
      have h : (u:R) ∈ maximalIdeal R := by
        simpa only [add_sub_cancel_right] using sub_mem (show (u:R)+t*c ∈ maximalIdeal R from hn)
          (Ideal.mul_mem_right c _ ht)
      exact h u.isUnit
    refine ⟨hw.unit,?_⟩
    rw [hw.unit_spec,sub_eq_iff_eq_add'.mp hc,hu,pow_succ,mul_add,mul_assoc]
  choose z hz he using hl
  refine ⟨z,?_,hz⟩
  intro i j hij
  by_contra h
  wlog hk : k i ≤ k j generalizing i j
  · exact this hij.symm (Ne.symm h) (le_of_not_ge hk)
  have hdiv : t^(k i+1) ∣ r j - r i := by
    have hh := dvd_sub (he i)
      ((pow_dvd_pow t (Nat.succ_le_succ hk)).trans (he j))
    rwa [hij,sub_sub_sub_cancel_left] at hh
  have hb := hdiv.trans (derivative_divides (hp i) (hp j) (hr.ne (Ne.symm h)))
  obtain ⟨u,hu⟩ := hd i
  rw [hu,pow_succ,mul_dvd_mul_iff_left (pow_ne_zero _ hne)] at hb
  exact ht (isUnit_of_dvd_unit hb u.isUnit)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Ramification
