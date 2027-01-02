module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Duhamel.Charge
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Above any fixed positive fraction of the box volume, a geometric tail pays for every word at once. Its price range is independent of the size of the box. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Duhamel

open Finset Filter Network Network.Flow
open scoped Classical Topology
open Acceleration.Start (geometric_count)

variable {A : Type} [Fintype A] {C t : ℝ} {n m d : ℕ}

def tailRate (A : Type) [Fintype A] (C : ℝ) (d : ℕ) :=
  2 * (max 1 (Fintype.card A:ℝ))^d * C^(2*d+1)

theorem small_tail (A : Type) [Fintype A] (C : ℝ) (d : ℕ) :
    ∀ᶠ t in 𝓝 (0:ℝ), tailRate A C d * |t| ≤ 1/2 := by
  have h : Tendsto (fun t : ℝ => tailRate A C d * |t|) (𝓝 0) (𝓝 0) := by
    simpa only [abs_zero,mul_zero] using ((continuous_abs.tendsto (0:ℝ)).const_mul (tailRate A C d))
  exact h.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/2))

theorem geometric (hC : 1 ≤ C) (ht : tailRate A C d * |t| ≤ 1/2) (hm : m ≤ d*n) :
    (Fintype.card A:ℝ)^m * (((n:ℝ)+2) * (|t|^n * C^(2*m+n))) ≤
      2 * ((1:ℝ)/2)^n := by
  have hp := zero_le_one.trans hC
  have hx : (Fintype.card A:ℝ)^m ≤ (max 1 (Fintype.card A:ℝ))^(d*n) :=
    (pow_le_pow_left₀ (Nat.cast_nonneg _) (le_max_right ..) _).trans
      (pow_le_pow_right₀ (le_max_left ..) hm)
  have hy : (n:ℝ)+2 ≤ 2^(n+1) := by
    exact_mod_cast (show n + 2 ≤ 2^(n+1) from Nat.lt_two_pow_self)
  have hz : C^(2*m+n) ≤ C^((2*d+1)*n) := by
    rw [add_mul,one_mul,mul_assoc]
    exact pow_le_pow_right₀ hC (by omega)
  have h₀ : 0 ≤ tailRate A C d * |t| := by unfold tailRate; positivity
  refine (mul_le_mul hx (mul_le_mul hy (mul_le_mul_of_nonneg_left hz (by positivity))
    (by positivity) (by positivity)) (by positivity) (by positivity)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h₀ ht n) zero_le_two)
  rw [tailRate,pow_succ 2,pow_mul (max _ _),pow_mul C,mul_pow,mul_pow,mul_pow]
  exact le_of_eq (by ring)

theorem all_words {X : Finset Site} (hC : 1 ≤ C) (ht : tailRate A C d * |t| ≤ 1/2)
    (hn : X.card ≤ d*n) {f g : (↥X → A) → ℝ}
    (hf : ∀ w, ‖f w‖ ≤ 1)
    (hg : ∀ w, ‖g w‖ ≤ ((n:ℝ)+2) * (|t|^n * C^(2*X.card+n))) :
    ‖∑ w, g w * f w‖ ≤ 2 * ((1:ℝ)/2)^n := by
  refine (norm_sum_le ..).trans (le_trans (sum_le_card_nsmul _ _
    (((n:ℝ)+2) * (|t|^n * C^(2*X.card+n))) (fun w _ => ?_)) ?_)
  · rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hf w)).trans (hg w)
  rw [nsmul_eq_mul,card_univ,Fintype.card_fun,Fintype.card_coe,Nat.cast_pow]
  exact geometric hC ht hn

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Duhamel
end
