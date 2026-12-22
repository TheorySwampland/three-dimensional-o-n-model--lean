module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Range.Weight
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge.Definition
public import Mathlib.Order.Filter.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The interior maximizer in `returnmark/transfer.md` (4) stays within
a finite number of offsets from the starting scale. The number may depend
on the fixed length k. This permits use of `spectrum/transfer.md` (2)
with a separate threshold for each fixed multiplier. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Range

open Budget Filter

variable {b : ℕ → ℝ} {ρ p C : ℝ} {i j v d : ℕ}

/-- `Charge.Regular` at a negative exponent is precisely the charge-two
condition of `branch/erasure.md` (1). -/
theorem regular_iff_weight (hd : 0 < d) :
    Charge.Regular b (-p) C d ↔ weight b p d ≤ C * b d := by
  rw [weight_le_iff hd, Charge.Regular]
  refine forall_congr' fun l => ?_
  change (0 < l → _) ↔ _
  refine forall_congr' fun hl => forall_congr' fun _ => ?_
  rw [Real.rpow_neg (by positivity), mul_right_comm C, ← div_eq_mul_inv,
    le_div_iff₀ (by positivity), mul_comm (b l)]

theorem regular_of_record (hb : ∀ n, 0 < b n) (hm : Antitone b) (hp : 0 ≤ p)
    (h : IsRecord (dyadicLog b) (-p) i) :
    Charge.Regular b (-p) ((2 : ℝ)^p) (2^i) := by
  apply (regular_iff_weight (by positivity)).mpr
  exact (weight_le_dyadicWeight hb hm hp i).trans_eq
    (congrArg ((2 : ℝ)^p * ·) (dyadicWeight_of_record hb h))

theorem regular_log (hb : ∀ n, 0 < b n) (hC : 0 < C)
    (h : Charge.Regular b (-ρ) C (2^v)) (hiv : i ≤ v) :
    dyadicLog b i - dyadicLog b v ≤ Real.logb 2 C + ρ * ((v : ℝ) - i) := by
  have hw := (le_dyadicWeight b ρ hiv).trans ((dyadicWeight_le_weight b ρ v).trans
    ((regular_iff_weight (by positivity)).mp h))
  have hu := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
    (mul_pos (by positivity) (hb _)) hw
  rw [log_dyadic_term hb, Real.logb_mul hC.ne' (hb _).ne'] at hu
  change _ ≤ Real.logb 2 C + dyadicLog b v at hu
  linarith only [hu]

/-- If l = 2^i maximizes the envelope at d = 2^j, the loss of
logarithmic length j-i is paid by the available length v-j. -/
theorem witness_gap (hb : ∀ n, 0 < b n) (hm : Antitone b) (hC : 0 < C)
    (h : Charge.Regular b (-ρ) C (2^v)) (hij : i ≤ j) (hjv : j ≤ v)
    (hw : dyadicWeight b p j = ((2 : ℝ)^i / 2^j)^p * b (2^i)) :
    (p - ρ) * ((j : ℝ) - i) ≤ Real.logb 2 C + ρ * ((v : ℝ) - j) := by
  have h₁ := regular_log hb hC h (hij.trans hjv)
  have he := (hm (Nat.pow_le_pow_right (by decide : 0 < 2) hjv)).trans
    ((self_le_dyadicWeight b p j).trans_eq hw)
  have h₂ := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (hb _) he
  rw [log_dyadic_term hb] at h₂
  change dyadicLog b v ≤ _ at h₂
  linarith only [h₁, h₂]

/-- One finite set of possible multipliers works for every inner radius
in a fixed block. No restriction on gaps preceding that block occurs. -/
theorem bounded_witness (hb : ∀ n, 0 < b n) (hm : Antitone b) (hC : 0 < C)
    (hρ : 0 ≤ ρ) (hp : ρ < p) (k : ℕ) :
    ∃ L : ℕ, ∀ v : ℕ, Charge.Regular b (-ρ) C (2^v) → ∀ j ≤ v, v ≤ j + k →
      ∃ i ≤ j, v ≤ i + L ∧ IsRecord (dyadicLog b) (-p) i ∧
        dyadicWeight b p j = ((2 : ℝ)^i / 2^j)^p * b (2^i) ∧
        (p - ρ) * ((j : ℝ) - i) ≤ Real.logb 2 C + ρ * ((v : ℝ) - j) := by
  obtain ⟨t, ht⟩ := exists_nat_gt ((Real.logb 2 C + ρ * k) / (p - ρ))
  refine ⟨t + k, fun v hv j hj hk => ?_⟩
  obtain ⟨i, hi, hr, hw⟩ := dyadicWeight_witness hb p j
  have hg := witness_gap hb hm hC hv hi hj hw
  refine ⟨i, hi, ?_, hr, hw, hg⟩
  have hvk : (v : ℝ) ≤ j + (k : ℝ) := by exact_mod_cast hk
  have hi' : (j : ℝ) ≤ i + (t : ℝ) := by
    rw [add_comm, ← sub_le_iff_le_add]
    apply le_of_mul_le_mul_left _ (sub_pos.mpr hp)
    exact hg.trans ((add_le_add_right
      (mul_le_mul_of_nonneg_left (by linarith only [hvk] : (v : ℝ) - j ≤ k) hρ) _).trans
      ((div_lt_iff₀' (sub_pos.mpr hp)).mp ht).le)
  have hij : j ≤ i + t := by exact_mod_cast hi'
  omega

/-- Upgrade separate eventual statements to simultaneous statements at
a finite collection of offsets. The filter can follow any chosen column. -/
theorem eventual_offsets {α : Type*} {f : Filter α} {P : α → ℕ → Prop}
    (h : ∀ m : ℕ, ∀ᶠ a in f, P a m) (L : ℕ) :
    ∀ᶠ a in f, ∀ m ≤ L, P a m :=
  (eventually_all_finite (Set.finite_Iic L)).mpr fun m _ => h m

theorem eventual_shift {P : ℕ → ℕ → Prop}
    (h : ∀ m : ℕ, ∀ᶠ i in atTop, P i (i + m)) (L : ℕ) :
    ∀ᶠ v in atTop, ∀ i ≤ v, v ≤ i + L → P i v := by
  have hu : ∀ m : ℕ, ∀ᶠ v in atTop, P (v - m) v := by
    intro m
    obtain ⟨N, hN⟩ := eventually_atTop.1 (h m)
    filter_upwards [eventually_ge_atTop (N + m)] with v hv
    simpa only [Nat.sub_add_cancel (by omega : m ≤ v)] using hN (v - m) (by omega)
  filter_upwards [eventual_offsets hu L] with v hv i hi hL
  simpa only [Nat.sub_sub_self hi] using hv (v - i) (by omega)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Range
end
