module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.Sparse
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Noise of the signed weights in the sparse observation channel.
All expectations here condition on the spins, so both P and v are fixed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.Sparse

def signedWeight (p l : ℝ) (r : Record) : ℝ :=
  (if r = some true then 1 else 0) / p - l

variable {p R t : ℝ}

theorem sum_weight_signedWeight (hp : 0 < p) (l q : ℝ) :
    (∑ r, weight p q r * signedWeight p l r) = q - l := by
  rw [Fintype.sum_option, Fintype.sum_bool]
  simp [weight, signedWeight]
  field_simp
  ring

theorem sum_weight_centered_sq (hp : 0 < p) (l q : ℝ) :
    (∑ r, weight p q r * (signedWeight p l r - (q - l)) ^ 2) = q / p - q ^ 2 := by
  rw [Fintype.sum_option, Fintype.sum_bool]
  simp [weight, signedWeight]
  field_simp
  ring

variable {I : Type*} [Fintype I] [DecidableEq I]

theorem sum_recordWeight_prod (p : ℝ) (P : I → ℝ) (u : I → Record → ℝ) :
    (∑ ω, recordWeight p P ω * ∏ k, u k (ω k)) =
      ∏ k, ∑ r, weight p (P k) r * u k r := by
  simpa only [recordWeight, Finset.prod_mul_distrib] using
    (Fintype.prod_sum (fun k r => weight p (P k) r * u k r)).symm

theorem sum_recordWeight_eval (p : ℝ) (P : I → ℝ) (i : I) (g : Record → ℝ) :
    (∑ ω, recordWeight p P ω * g (ω i)) = ∑ r, weight p (P i) r * g r := by
  let u (k : I) (r : Record) := if k = i then g r else 1
  have hu (ω : I → Record) : (∏ k, u k (ω k)) = g (ω i) := by simp [u]
  have hs (k : I) : (∑ r, weight p (P k) r * u k r) =
      if k = i then (∑ r, weight p (P k) r * g r) else 1 := by
    by_cases hk : k = i
    · simp only [u, ite_eq_left hk]
    · simp only [u, ite_eq_right hk, mul_one, sum_weight]
  simpa only [hu, hs, Finset.prod_ite_eq', Finset.mem_univ, ite_true] using
    sum_recordWeight_prod p P u

theorem sum_recordWeight_signedWeight (hp : 0 < p) (l : ℝ) (P : I → ℝ) (i : I) :
    (∑ ω, recordWeight p P ω * signedWeight p l (ω i)) = P i - l :=
  (sum_recordWeight_eval p P i (signedWeight p l)).trans (sum_weight_signedWeight hp l _)

private theorem sum_recordWeight_pair_zero (p : ℝ) (P : I → ℝ) {i j : I} (hij : i ≠ j)
    (g h : Record → ℝ) (hg : (∑ r, weight p (P i) r * g r) = 0) :
    (∑ ω, recordWeight p P ω * (g (ω i) * h (ω j))) = 0 := by
  let u (k : I) (r : Record) := (if k = i then g r else 1) * (if k = j then h r else 1)
  have hu (ω : I → Record) : (∏ k, u k (ω k)) = g (ω i) * h (ω j) := by
    simp only [u, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, ite_true]
  have he := sum_recordWeight_prod p P u
  simp_rw [hu] at he
  refine he.trans (Finset.prod_eq_zero (Finset.mem_univ i) ?_)
  simpa [u, hij] using hg

/-- The off-diagonal terms vanish for independent centered site readings. -/
theorem sum_recordWeight_centered_sq (p : ℝ) (P : I → ℝ) (f : I → Record → ℝ)
    (hf : ∀ i, (∑ r, weight p (P i) r * f i r) = 0) :
    (∑ ω, recordWeight p P ω * (∑ i, f i (ω i)) ^ 2) =
      ∑ i, ∑ r, weight p (P i) r * (f i r) ^ 2 := by
  simp only [sq, Finset.sum_mul_sum]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm, Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · exact sum_recordWeight_eval p P i (fun r => f i r * f i r)
  · intro j _ hji
    exact sum_recordWeight_pair_zero p P hji.symm (f i) (f j) (hf i)

theorem noise_sq_eq (hp : 0 < p) (l : ℝ) (P v : I → ℝ) :
    (∑ ω, recordWeight p P ω * (∑ i, (signedWeight p l (ω i) - (P i - l)) * v i) ^ 2) =
      ∑ i, (P i / p - (P i) ^ 2) * (v i) ^ 2 := by
  let f (i : I) (r : Record) := (signedWeight p l r - (P i - l)) * v i
  have hf (i : I) : (∑ r, weight p (P i) r * f i r) = 0 := by
    simp only [f, ← mul_assoc, ← Finset.sum_mul]
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_weight,
      sum_weight_signedWeight hp, one_mul, sub_self, zero_mul]
  refine (sum_recordWeight_centered_sq p P f hf).trans (Finset.sum_congr rfl fun i _ => ?_)
  simp only [f, mul_pow, ← mul_assoc, ← Finset.sum_mul, sum_weight_centered_sq hp]

theorem noise_sq_le (hp : 0 < p) (l : ℝ) {P : I → ℝ} (hP : ∀ i, P i ∈ Set.Icc 0 1)
    (v : I → ℝ) :
    (∑ ω, recordWeight p P ω * (∑ i, (signedWeight p l (ω i) - (P i - l)) * v i) ^ 2) ≤
      ∑ i, (v i) ^ 2 / p := by
  rw [noise_sq_eq hp]
  refine Finset.sum_le_sum fun i _ => ?_
  have h := (sub_le_self (P i / p) (sq_nonneg (P i))).trans
    (div_le_div_of_nonneg_right (hP i).2 hp.le)
  exact (mul_le_mul_of_nonneg_right h (sq_nonneg (v i))).trans_eq (by ring)

theorem scaled_noise_sq_le (ht : 0 < t) (hR : t ≤ R)
    (hc : (Fintype.card I : ℝ) ≤ R ^ 3) (l : ℝ) {P v : I → ℝ}
    (hP : ∀ i, P i ∈ Set.Icc 0 1) (hv : ∀ i, |v i| ≤ 1) :
    (∑ ω, recordWeight (t ^ 2 / R ^ 2) P ω *
      (R ^ (-(5 : ℝ) / 2) * ∑ i, (signedWeight (t ^ 2 / R ^ 2) l (ω i) - (P i - l)) * v i) ^ 2)
        ≤ 1 / t ^ 2 := by
  have hR₀ := ht.trans_le hR
  let p := t ^ 2 / R ^ 2
  have hp : 0 < p := by unfold p; positivity
  have hsum : (∑ i, (v i) ^ 2 / p) ≤ R ^ 3 / p := by
    calc
      _ ≤ ∑ _i : I, 1 / p := by
        refine Finset.sum_le_sum fun i _ => div_le_div_of_nonneg_right ?_ hp.le
        simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg _) (hv i) 2
      _ = (Fintype.card I : ℝ) / p := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one_div]
      _ ≤ _ := div_le_div_of_nonneg_right hc hp.le
  have he : (R ^ (-(5 : ℝ) / 2)) ^ 2 = (R ^ 5)⁻¹ := by
    rw [← Real.rpow_mul_natCast hR₀.le,
      show -(5 : ℝ) / 2 * ((2 : ℕ) : ℝ) = -((5 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg hR₀.le, Real.rpow_natCast]
  let z (ω : I → Record) := ∑ i, (signedWeight p l (ω i) - (P i - l)) * v i
  calc
    _ = (R ^ 5)⁻¹ * ∑ ω, recordWeight p P ω * (z ω) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ω _ => ?_
      rw [mul_pow, he, mul_left_comm]
    _ ≤ (R ^ 5)⁻¹ * (R ^ 3 / p) :=
      mul_le_mul_of_nonneg_left ((noise_sq_le hp l hP v).trans hsum) (by positivity)
    _ = _ := by unfold p; field_simp

theorem scaled_sub_sq_le (ht : 0 < t) (hR : t ≤ R)
    (hc : (Fintype.card I : ℝ) ≤ R ^ 3) (l : ℝ) {P v : I → ℝ}
    (hP : ∀ i, P i ∈ Set.Icc 0 1) (hv : ∀ i, |v i| ≤ 1) :
    (∑ ω, recordWeight (t ^ 2 / R ^ 2) P ω *
      (R ^ (-(5 : ℝ) / 2) * (∑ i, signedWeight (t ^ 2 / R ^ 2) l (ω i) * v i) -
        R ^ (-(5 : ℝ) / 2) * (∑ i, (P i - l) * v i)) ^ 2) ≤ 1 / t ^ 2 := by
  simpa only [sub_mul, Finset.sum_sub_distrib, mul_sub] using scaled_noise_sq_le ht hR hc l hP hv

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.Sparse
