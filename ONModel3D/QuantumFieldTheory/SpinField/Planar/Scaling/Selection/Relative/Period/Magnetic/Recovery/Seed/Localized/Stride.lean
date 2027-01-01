module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Localized.Roll
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! A real sequence with only nondecaying positive roots cannot tend to zero on a single arithmetic progression unless it vanishes identically. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed.Localized

open Filter Finset Module
open scoped Topology Classical

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

variable {l : List ℝ} {x : ℕ → ℝ} {d : ℕ}

theorem stride_zero (hl : ∀ c ∈ l, 1 ≤ c) (hx : kill l x = 0) (hd : 0 < d)
    (ht : Tendsto (fun n => x (d*n)) atTop (𝓝 0)) : x = 0 := by
  induction l generalizing x with
  | nil => exact hx
  | cons c l ih =>
    have hc := hl c (List.mem_cons_self ..)
    have hu (a) (ha : a ∈ l) := hl a (List.mem_cons_of_mem c ha)
    have hk : kill l (diff c x) = 0 := hx
    have hv : kill l (roll c (diff c x) d) = 0 := by rw [kill_roll,hk,roll_zero]
    have hr := (ht.comp (tendsto_add_atTop_nat 1)).sub (ht.const_mul (c^d))
    rw [mul_zero,sub_zero] at hr
    have he : diff c x = 0 := by
      apply roll_injective hk (fun a ha => one_pos.trans_le (hu a ha)) (one_pos.trans_le hc) hd
      refine ih hu hv (hr.congr fun n => ?_)
      rw [roll_diff,smul_eq_mul,← Nat.mul_succ]
      rfl
    have hz : |x 0| ≤ |(0:ℝ)| := by
      apply ge_of_tendsto ht.abs
      filter_upwards with n
      have hn : x (d*n) = c^(d*n) * x 0 := by
        simpa only [zero_add,smul_eq_mul] using geometric he (d*n) 0
      rw [hn,abs_mul,abs_of_pos (pow_pos (one_pos.trans_le hc) _)]
      exact le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀ hc)
    have h₀ : x 0 = 0 := abs_nonpos_iff.mp (hz.trans_eq abs_zero)
    funext n
    simpa only [zero_add,h₀,smul_zero,Pi.zero_apply] using geometric he n 0

theorem scale_kill {r : ℝ} (l : List ℝ) {x : ℕ → E} (hx : kill l x = 0) :
    kill (l.map (r * ·)) (fun n => r^n • x n) = 0 := by
  induction l generalizing x with
  | nil =>
    change x = 0 at hx
    funext n
    change r^n • x n = 0
    rw [hx,Pi.zero_apply,smul_zero]
  | cons c l ih =>
    have hf : diff (r*c) (fun n => r^n • x n) = r • (fun n => r^n • diff c x n) := by
      funext n
      simp only [diff,Pi.smul_apply,smul_sub,smul_smul,pow_succ',mul_assoc,mul_comm c (r^n)]
    rw [List.map_cons,kill,hf,kill_smul,ih hx,smul_zero]

theorem normalized_zero {r : ℝ} (hr : 0 < r)
    (hl : ∀ c ∈ l, r⁻¹ ≤ c) (hx : kill l x = 0) (hd : 0 < d)
    (ht : Tendsto (fun n => r^(d*n) * x (d*n)) atTop (𝓝 0)) : x = 0 := by
  have hh := stride_zero (fun c hc => ?_) (scale_kill (r := r) l hx) hd ht
  · funext n
    exact (smul_eq_zero.mp (congrFun hh n)).resolve_left (pow_pos hr n).ne'
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hc
  rw [mul_comm]
  exact (inv_le_iff_one_le_mul₀ hr).mp (hl _ hu)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed.Localized
end
