module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Drift.Time
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Pinch.Charge
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! The static side of the split at all deterministic cuts of positive/pinch.md (6).
The gain from the dyadic row cells only uses the unmarked tables. The column mark is kept
through the separate, undivided bound, then the two are combined by a geometric mean. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Cut

open Matrix Finset Schatten Low
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Insert (within)

variable {V C n : Type} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
  [Fintype n] [DecidableEq n] {K m R M : ℕ}

omit [DecidableEq V] in
theorem charge_zero (H : V → Fin (R+1)) (T : Fin m → Matrix V C ℝ) :
    phaseCharge T (faceCell H 0) = fourthMean (fun u => norm 4 (T u)) := by
  refine (pow_left_inj₀ (phaseCharge_nonneg _ _) (show 0 ≤ fourthMean (fun u => norm 4 (T u)) from Real.sqrt_nonneg _) four_ne_zero).mp ?_
  rw [phaseCharge_pow, fourthMean_pow]
  congr 1
  refine sum_congr rfl fun u _ => ?_
  have : Subsingleton (Fin (2^0)) := by rw [pow_zero]; infer_instance
  have h (t : Fin (2^0)) : rowPart (faceCell H 0) t (T u) = T u :=
    rowPart_eq_self (fun x => Subsingleton.elim _ _) _
  simp [h]

theorem dyadic_gain (hM : 0 < M) {γ : ℝ} (hγ : 0 ≤ γ) (hγ' : γ ≤ 1/4) :
    ((2:ℝ)^Nat.log 2 M) ^ (-γ) ≤ 2 * (M:ℝ)^(-γ) := by
  have h1 : (M:ℝ) ≤ 2 * (2:ℝ)^Nat.log 2 M := by
    have h2 := (Nat.lt_pow_succ_log_self one_lt_two M).le
    rw [pow_succ, mul_comm] at h2
    exact_mod_cast h2
  have h2 := Real.rpow_le_rpow_of_nonpos (show (0:ℝ) < M by positivity) h1 (neg_nonpos.mpr hγ)
  rw [Real.mul_rpow zero_le_two (by positivity), Real.rpow_neg zero_le_two, inv_mul_le_iff₀
    (by positivity)] at h2
  exact h2.trans (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le (show (1:ℝ) ≤ 2 by norm_num)
    (show γ ≤ 1 by linarith) |>.trans_eq (Real.rpow_one _)) (by positivity))

theorem phase_gain (hM : 0 < M) {γ : ℝ} (hγ' : γ ≤ 1/4) :
    (2:ℝ) / M ≤ (2 * (M:ℝ)^(-γ))^4 := by
  have hm : (1:ℝ) ≤ M := by exact_mod_cast hM
  rw [mul_pow, ← Real.rpow_mul_natCast (by positivity : (0:ℝ) ≤ M)]
  rw [div_eq_mul_inv, ← Real.rpow_neg_one]
  exact mul_le_mul (by norm_num) (Real.rpow_le_rpow_of_exponent_le hm (by push_cast; linarith))
    (by positivity) (by norm_num)

/-- Dyadic fourth sums over cells up to one face pay for arbitrary fixed cuts, including
the cuts within a face. -/
theorem static_total (step : V × Fin m ≃ Fin K) (H : V → Fin (R+1)) (hK : K ≤ m^2)
    (hm : 0 < m) {w : Fin K → ℝ} {l γ : ℝ} (hl : 0 ≤ l) (hw : ∀ k, w k ^ 2 ≤ l / m)
    (hγ : 0 ≤ γ) (hγ' : γ ≤ 1/4) (τ : ℕ) (e : n → ℕ) (c : n → ℝ) (p : n → C)
    (hc : ∀ x, ∑ a with p a = x, c a ^ 2 ≤ 1) (T : Fin m → Matrix V C ℝ) {a : ℝ} (ha : 0 ≤ a)
    (hT : ∀ k : ℕ, 2^k ≤ R+1 → phaseCharge T (faceCell H k) ≤ a * ((2:ℝ)^k)^(-γ))
    (hM : 0 < M) :
    ∑ t, norm 4 (within Fin.val (part K (divide step H M) t) (phaseRows step w τ e c p T)) ^ 4 ≤
      (√2 * √l * (2*a * (M:ℝ)^(-γ)))^4 := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hL : 0 ≤ √2 * √l := by positivity
  by_cases h : M ≤ R+1
  · let f := faceCell H (Nat.log 2 M)
    let g : Fin m → Unit := fun _ => ()
    have h1 := (part_label (divide step H M) (fun k : Fin K =>
      (f (step.symm k).1, g (step.symm k).2)) (fun _ _ he => Prod.ext (divide_coarse h he) rfl)
      (phaseRows step w τ e c p T)).trans (phaseRows_sum step hl hw τ e c p hc T f g
        (d := m) fun b => by simp [g])
    rw [div_self hm'.ne', one_mul, ← phaseCharge_pow, ← mul_pow] at h1
    have h2 := hT _ ((Nat.pow_log_le_self 2 hM.ne').trans h)
    have h3 := mul_le_mul_of_nonneg_left (dyadic_gain hM hγ hγ') ha
    refine h1.trans (pow_le_pow_left₀ (mul_nonneg hL (phaseCharge_nonneg _ _))
      (mul_le_mul_of_nonneg_left ?_ hL) 4)
    exact h2.trans (h3.trans_eq (by ring))
  by_cases hmM : M ≤ m
  · let g := fun u : Fin m => equal m M u.val
    have h1 := (part_label (divide step H M) (fun k : Fin K =>
      (H (step.symm k).1, g (step.symm k).2)) (fun _ _ he => divide_fine h hmM he)
      (phaseRows step w τ e c p T)).trans
        (phaseRows_sum step hl hw τ e c p hc T H g (phase_count hM hmM))
    have h2 := hT 0 (by simp)
    rw [charge_zero, pow_zero, Real.one_rpow, mul_one] at h2
    have h3 := (phaseCharge_le T H).trans h2
    have h4 : (2:ℝ)*m/M/m = 2/M := by field_simp
    rw [h4, ← phaseCharge_pow] at h1
    refine h1.trans ?_
    rw [mul_pow (√2 * √l), show 2*a * (M:ℝ)^(-γ) = 2 * (M:ℝ)^(-γ) * a by ring,
      mul_pow (2 * (M:ℝ)^(-γ))]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (phase_gain hM hγ')
      (pow_le_pow_left₀ (phaseCharge_nonneg _ _) h3 4) (by positivity) (by positivity)) (by positivity)
  · have h0 (t : Fin (count M)) : within Fin.val (part K (divide step H M) t)
        (phaseRows step w τ e c p T) = 0 := by
      rw [divide_empty h hmM hK]
      ext k a
      simp [within]
    simp only [h0, Schatten.norm_zero (by norm_num : (1:ℝ) < 4), zero_pow four_ne_zero, sum_const_zero]
    positivity

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Cut
end
