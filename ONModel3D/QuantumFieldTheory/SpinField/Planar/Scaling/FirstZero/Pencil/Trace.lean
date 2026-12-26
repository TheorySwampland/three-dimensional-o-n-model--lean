module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Pencil.Series.Basic

/-! At the proposed reciprocal zero the first two terms cancel.
Grouping even and odd terms then leaves nonnegative differences.
The first surviving pair gives a strict bound on the quadratic
coefficient, and the two recurrences propagate its vanishing. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Pencil

private theorem zero_second {d : ℕ → ℝ} (hd : ∀ n, 0 ≤ d n) (h0 : d 0 = 1) (h1 : d 1 = 1)
    (hstep : ∀ n : ℕ, ((n : ℝ) + 1) * d (n+1) ≤ d n)
    (hs : HasSum (fun n => (-1 : ℝ)^n * d n) 0) : d 2 = 0 := by
  have he := hs.summable.comp_injective
    (show Function.Injective (fun n : ℕ => 2*n) by intro x y h; dsimp at h; omega)
  have ho := hs.summable.comp_injective
    (show Function.Injective (fun n : ℕ => 2*n+1) by intro x y h; dsimp at h; omega)
  have hp : HasSum (fun n => d (2*n) - d (2*n+1)) 0 := by
    have hh := he.hasSum.add ho.hasSum
    rw [← hs.unique (HasSum.even_add_odd he.hasSum ho.hasSum)] at hh
    refine hh.congr_fun fun n => ?_
    simp [Function.comp_apply,pow_succ,pow_mul,sub_eq_add_neg]
  have hn (n : ℕ) : 0 ≤ d (2*n) - d (2*n+1) := by
    cases n with
    | zero => simp [h0,h1]
    | succ n =>
      refine sub_nonneg.mpr (le_trans ?_ (hstep _))
      exact le_mul_of_one_le_left (hd _) (le_add_of_nonneg_left (Nat.cast_nonneg _))
  have h := hp.summable.le_tsum 1 fun n _ => hn n
  rw [hp.tsum_eq] at h
  have h₂ := hstep 2
  norm_num at h h₂
  linarith only [h,h₂,hd 2]

private theorem next_zero {x y : ℂ} {C : ℝ} {n : ℕ}
    (h : ((n : ℝ)+1) * ‖y‖ ≤ C * ‖x‖) (hx : x = 0) : y = 0 := by
  rw [hx,norm_zero,mul_zero] at h
  exact norm_eq_zero.mp (le_antisymm (nonpos_of_mul_nonpos_right h (by positivity)) (norm_nonneg _))

theorem thin_of_second {c : Data} {B C : ℝ}
    (hl : ∀ j k : ℕ, ((j : ℝ) + 1) * ‖c (j+1) k‖ ≤ C * ‖c j k‖)
    (hu : ∀ k : ℕ, ((k : ℝ)+1) * ‖c 0 (k+1)‖ ≤ B * ‖c 0 k‖)
    (h₂ : c 0 2 = 0) : Thin c := by
  have hrow (k : ℕ) (hk : 2 ≤ k) : c 0 k = 0 := by
    induction k, hk using Nat.le_induction with
    | base => exact h₂
    | succ k _ ih => exact next_zero (hu k) ih
  intro j k hk
  induction j with
  | zero => exact hrow k hk
  | succ j ih => exact next_zero (hl j k) ih

theorem thin_of_trace {c : Data} {B C : ℝ} (hc : Bound c C) (hC : 0 ≤ C) (hB : 0 < B)
    (h0 : c 0 0 = 1) (h1 : c 0 1 = (B : ℂ))
    (hr : ∀ k, c 0 k = ((‖c 0 k‖ : ℝ) : ℂ))
    (hl : ∀ j k : ℕ, ((j : ℝ) + 1) * ‖c (j+1) k‖ ≤ C * ‖c j k‖)
    (hu : ∀ k : ℕ, ((k : ℝ)+1) * ‖c 0 (k+1)‖ ≤ B * ‖c 0 k‖)
    (hz : value c (0,-(B : ℂ)⁻¹) = 0) : Thin c := by
  have hs := hc.summable hC (0,-(B : ℂ)⁻¹)
  have ht : HasSum (fun k => term c (0,-(B : ℂ)⁻¹) (0,k)) 0 := by
    rw [value,hs.tsum_prod,tsum_eq_single 0] at hz
    · exact hz ▸ (hs.prod_factor 0).hasSum
    · intro j hj
      simp [term,zero_pow hj]
  let d (k : ℕ) := ‖c 0 k‖ * B⁻¹ ^ k
  have hd : HasSum (fun n => (-1 : ℝ)^n * d n) 0 := by
    apply Complex.hasSum_ofReal.mp
    rw [Complex.ofReal_zero]
    refine ht.congr_fun fun k => ?_
    simp only [d,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_inv,
      Complex.ofReal_neg,Complex.ofReal_one,term,pow_zero,mul_one,← hr]
    rw [mul_left_comm,← mul_pow,neg_one_mul]
  have hstep (k : ℕ) : ((k : ℝ)+1) * d (k+1) ≤ d k := by
    unfold d
    rw [← mul_assoc]
    refine (mul_le_mul_of_nonneg_right (hu k) (by positivity)).trans_eq ?_
    rw [pow_succ]
    field_simp
  have he := zero_second (d := d) (fun k => by unfold d; positivity)
    (by simp [d,h0]) (by simp [d,h1,Complex.norm_real,abs_of_pos hB,hB.ne']) hstep hd
  exact thin_of_second hl hu
    (norm_eq_zero.mp ((mul_eq_zero.mp he).resolve_right (by positivity)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Pencil
