module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Shoulder.Rate.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Summing shell prices at the point of contact -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Sum

open Filter Real
open scoped Topology

variable {v q s b C : ℝ} {f : ℕ → ℝ}

def D (b s : ℝ) := 1 + 1/(-log b) + 1/(1-b^s)

theorem D_pos (hb : 0 < b) (hb' : b < 1) (hs : 0 < s) : 0 < D b s := by
  have h₁ := neg_pos.mpr (log_neg hb hb')
  have h₂ := sub_pos.mpr (rpow_lt_one hb.le hb' hs)
  unfold D
  positivity

private theorem index (hb : 0 < b) (hb' : b < 1) (hv : 0 < v) (hu : v ≤ 1) (hq : q ≤ 1) :
    ∃ k : ℕ, q*b^k ≤ v ∧ (k:ℝ) ≤ (1+1/(-log b))*(1+|log v|) := by
  let k := ⌈(-log v)/(-log b)⌉₊
  have hp := neg_pos.mpr (log_neg hb hb')
  have hn := neg_nonneg.mpr (log_nonpos hv.le hu)
  refine ⟨k,?_,?_⟩
  · refine (mul_le_of_le_one_left (pow_nonneg hb.le k) hq).trans ?_
    rw [← log_le_log_iff (by positivity) hv,log_pow]
    linarith only [(div_le_iff₀ hp).mp (show -log v/(-log b) ≤ k from Nat.le_ceil _)]
  have hc : (k:ℝ) < -log v/(-log b) + 1 := Nat.ceil_lt_add_one (div_nonneg hn hp.le)
  have hn' := div_nonneg zero_le_one hp.le
  rw [abs_of_nonpos (log_nonpos hv.le hu)]
  linarith only [hc,hn,hn',show -log v/(-log b) = 1/(-log b)*(-log v) by ring]

private theorem remainder (hb : 0 < b) (hb' : b < 1) (hs : 0 < s) (hC : 0 ≤ C)
    (hv : 0 < v) (hq : 0 < q) (hf : Tendsto f atTop (𝓝 0))
    (hd : ∀ n : ℕ, f n - f (n+1) ≤ C*(min v (q*b^n))^s) (k : ℕ) :
    f k ≤ C/(1-b^s)*(q*b^k)^s := by
  have hi (n : ℕ) : f k ≤ f (k+n) + ∑ j ∈ Finset.range n, C*(q*b^k)^s*(b^s)^j := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ,← Nat.add_assoc]
      have he := (hd (k+n)).trans (mul_le_mul_of_nonneg_left
        (rpow_le_rpow (by positivity) (min_le_right ..) hs.le) hC)
      rw [pow_add,← mul_assoc,mul_rpow (by positivity) (by positivity),
        ← rpow_natCast_mul hb.le,mul_comm (n:ℝ) s,rpow_mul_natCast hb.le] at he
      linarith only [ih,he]
  have hh := (hasSum_geometric_of_lt_one (rpow_nonneg hb.le _) (rpow_lt_one hb.le hb' hs)).mul_left
    (C*(q*b^k)^s)
  have ht : Tendsto (fun j : ℕ => f (k+j)) atTop (𝓝 0) :=
    hf.comp (tendsto_atTop_mono (fun i : ℕ => Nat.le_add_left i k) tendsto_id)
  exact (ge_of_tendsto' (ht.add hh.tendsto_sum_nat) hi).trans_eq (by ring)

/-- A short arm caps each shell until the geometric scale drops below its length. -/
theorem short (hb : 0 < b) (hb' : b < 1) (hs : 0 < s) (hC : 0 ≤ C)
    (hv : 0 < v) (hu : v ≤ 1) (hq : 0 < q) (hq' : q ≤ 1)
    (hf : Tendsto f atTop (𝓝 0))
    (hd : ∀ n : ℕ, f n - f (n+1) ≤ C*(min v (q*b^n))^s) :
    f 0 ≤ C*D b s*v^s*(1+|log v|) := by
  obtain ⟨k,hkv,hk⟩ := index hb hb' hv hu hq'
  have hi (j : ℕ) : f 0 ≤ f j + (j:ℝ)*(C*v^s) := by
    induction j with
    | zero => simp
    | succ j hj =>
      have hx := (hd j).trans (mul_le_mul_of_nonneg_left
        (rpow_le_rpow (by positivity) (min_le_left ..) hs.le) hC)
      push_cast
      linarith only [hx,hj]
  have ha := sub_pos.mpr (rpow_lt_one hb.le hb' hs)
  have ht := remainder hb hb' hs hC hv hq hf hd k
  have hd' := ht.trans (mul_le_mul_of_nonneg_left (rpow_le_rpow (by positivity) hkv hs.le)
    (div_nonneg hC ha.le))
  have hc : 0 ≤ C/(1-b^s)*v^s := by positivity
  refine (hi k).trans ((add_le_add
    (hd'.trans (le_mul_of_one_le_right hc (le_add_of_nonneg_right (abs_nonneg (log v)))))
    (mul_le_mul_of_nonneg_right hk (by positivity))).trans_eq ?_)
  unfold D
  ring

theorem long (hb : 0 < b) (hb' : b < 1) (hs : 0 < s) (hC : 0 ≤ C)
    (hv : 0 < v) (hq : 0 < q) (hf : Tendsto f atTop (𝓝 0))
    (hd : ∀ n : ℕ, f n - f (n+1) ≤ C*(min v (q*b^n))^s) :
    f 0 ≤ C*D b s*q^s := by
  have ht := remainder hb hb' hs hC hv hq hf hd 0
  rw [pow_zero,mul_one] at ht
  have hp := neg_pos.mpr (log_neg hb hb')
  have he : C/(1-b^s) ≤ C*D b s := by
    unfold D
    rw [mul_add,mul_one_div]
    exact le_add_of_nonneg_left (by positivity)
  exact ht.trans (mul_le_mul_of_nonneg_right he (by positivity))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Sum
end
