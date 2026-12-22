module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Range.Record
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Comparison
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The maximizing charge radius for a magnetic record lies within a
fixed factor of that record. The reverse estimate on one visit is
needed only at radii that are themselves charge records. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Qualification

open Budget Filter Long.Range

variable {a b : ℕ → ℝ} {T : ℕ → Prop} {ρ δ A B D : ℝ}

/-- Enlarge an eventual comparison by the finite cost of the first
indices. No implication at a nonqualifying index is needed. -/
theorem uniform_bound (ha : ∀ i, 0 < a i) (hB : 0 < B)
    (h : ∀ᶠ i in atTop, T i → b i ≤ B * a i) :
    ∃ K : ℝ, 0 < K ∧ ∀ i, T i → b i ≤ K * a i := by
  obtain ⟨n, hn⟩ := eventually_atTop.mp h
  obtain ⟨j, _, hj⟩ := (Finset.Iic n).exists_max_image (fun i => b i / a i)
    ⟨n, Finset.mem_Iic.mpr le_rfl⟩
  refine ⟨max B (b j / a j), hB.trans_le (le_max_left _ _), fun i hi => ?_⟩
  rcases le_total n i with hni | hin
  · exact (hn i hni hi).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (ha i).le)
  · exact (div_le_iff₀ (ha i)).mp ((hj i (Finset.mem_Iic.mpr hin)).trans (le_max_right _ _))

/-- The loss between the terminal and maximizing scales has coefficient
ρ - δ. The comparison in the reverse direction is applied only at the
maximizer, where its premise follows from the tilted maximum. -/
theorem close_witness (ha : ∀ i, 0 < a i) (hb : ∀ n, 0 < b n) (hm : Antitone b)
    (hρ : 0 ≤ ρ) (hδ : δ < ρ) (hA : 0 < A) (hB : 0 < B)
    (hupper : ∀ v, a v ≤ A * dyadicWeight b ρ v)
    (hlower : ∀ i, Charge.Regular b (-ρ) ((2 : ℝ)^ρ) (2^i) → b (2^i) ≤ B * a i)
    (hvisit : ∀ v, T v → ∀ i ≤ v,
      Real.logb 2 (a i) - Real.logb 2 (a v) ≤ D + δ * ((v : ℝ) - i)) :
    ∃ L : ℕ, ∀ v, T v → ∃ i ≤ v, v ≤ i + L ∧ IsRecord (dyadicLog b) (-ρ) i ∧
      dyadicWeight b ρ v = ((2 : ℝ)^i / 2^v)^ρ * b (2^i) := by
  obtain ⟨L, hL⟩ := exists_nat_gt ((Real.logb 2 A + Real.logb 2 B + D) / (ρ - δ))
  refine ⟨L, fun v hv => ?_⟩
  obtain ⟨i, hi, hr, he⟩ := dyadicWeight_witness hb ρ v
  refine ⟨i, hi, ?_, hr, he⟩
  have hu := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (ha v) (hupper v)
  have hl := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (hb _)
    (hlower i (regular_of_record hb hm hρ hr))
  rw [he, Real.logb_mul hA.ne' (mul_pos (by positivity) (hb _)).ne', log_dyadic_term hb] at hu
  rw [Real.logb_mul hB.ne' (ha _).ne'] at hl
  change dyadicLog b i ≤ _ at hl
  have hg : (v : ℝ) - i ≤ L := by
    apply le_of_mul_le_mul_left _ (sub_pos.mpr hδ)
    exact le_trans (by linarith only [hu, hl, hvisit v hv i hi])
      ((div_lt_iff₀' (sub_pos.mpr hδ)).mp hL).le
  have h : (v : ℝ) ≤ i + (L : ℝ) := by linarith only [hg]
  exact_mod_cast h

/-- At a true dyadic charge record the previous scale has a fixed
relative upper bound, with no loss from filling the integer radii. -/
theorem previous_of_record (hb : ∀ n, 0 < b n) {i : ℕ}
    (hr : IsRecord (dyadicLog b) (-ρ) (i+1)) :
    b (2^i) ≤ (2 : ℝ)^ρ * b (2^(i+1)) := by
  apply (Real.logb_le_logb (by norm_num : (1 : ℝ) < 2) (hb _)
    (mul_pos (by positivity) (hb _))).mp
  rw [Real.logb_mul (by positivity) (hb _).ne', Real.logb_rpow (by norm_num) (by norm_num)]
  change dyadicLog b i ≤ ρ + dyadicLog b (i+1)
  have h := hr i (Nat.le_succ i)
  rw [Nat.cast_succ] at h
  linarith only [h]

/-- Log convexity propagates the maximizing value to the terminal
radius. The number of intermediate dyadic steps is uniformly bounded. -/
theorem regular_of_close (hb : ∀ n, 0 < b n) (hm : Antitone b)
    (hmid : ∀ m n, b (m+n) ^ 2 ≤ b m * b (m+2*n)) (hρ : 0 ≤ ρ)
    (L : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ v : ℕ, L < v → ∀ i ≤ v, v ≤ i + L →
      IsRecord (dyadicLog b) (-ρ) i →
      dyadicWeight b ρ v = ((2 : ℝ)^i / 2^v)^ρ * b (2^i) →
      Charge.Regular b (-ρ) C (2^v) := by
  obtain ⟨c, hc, hp⟩ := Threshold.propagate_lower (fun n => (hb n).le) hm hmid
    (a := 1) (b := (2 : ℝ)^ρ) zero_lt_one (by positivity) (2^(L+1))
  refine ⟨(2 : ℝ)^ρ / c, by positivity, fun v hv i hi hL hr he => ?_⟩
  apply (regular_iff_weight (by positivity)).mpr
  refine (weight_le_dyadicWeight hb hm hρ v).trans ?_
  rw [div_mul_eq_mul_div, le_div_iff₀ hc, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hw : dyadicWeight b ρ v ≤ b (2^i) := by
    rw [he]
    refine mul_le_of_le_one_left (hb _).le (Real.rpow_le_one (by positivity) ?_ hρ)
    exact (div_le_one (by positivity)).mpr (pow_le_pow_right₀ (by norm_num) hi)
  refine (mul_le_mul_of_nonneg_right hw hc.le).trans ?_
  rw [mul_comm]
  cases i with
  | zero => omega
  | succ i =>
    refine (hp (2^i) _ (hb _) (previous_of_record hb hr)
      (by rw [one_mul, pow_succ'])).trans (hm ?_)
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Qualification
