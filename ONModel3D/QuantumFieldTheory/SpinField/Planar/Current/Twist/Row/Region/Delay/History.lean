module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Region.Delay
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith

/-! A fixed history constant is enough at the earlier radius. It
determines the inner lower bound and thus the required enlargement,
but all delay functions are chosen before the physical record. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Region

open Filter NonGaussian Threshold StatisticalMechanics PhaseDiagram
open PhaseDiagram.Threshold (Side)
open Scaling.Thermal Scaling.Thermal.Length
open Critical (slidingConstant slidingConstant_pos)
open Weak (level)
open Weak.Lower (portion portion_pos allowance allowance_pos)
open Weak.Choose (width)
open Jump (discount)

variable {l L B : ℕ} {δ a ξ M : ℝ}

namespace Delay

theorem interior (ha : a ≤ 1/2) (h₀ : 0 ≤ a) (T : ℕ) :
    ∀ᶠ s : ℕ in atTop, ∀ j : ℕ, Nat.log 2 s - ⌊a * (Nat.log 2 s : ℝ)⌋₊ ≤ j →
      T ≤ 2^j ∧ ((Nat.log 2 s - j : ℕ) : ℝ) ≤ a * (Nat.log 2 s : ℝ) := by
  filter_upwards [eventually_ge_atTop (2^(T+T) : ℕ)] with s hs j hj
  let n := Nat.log 2 s
  have hn : T+T ≤ n :=
    Nat.le_log_of_pow_le (by decide : 1 < 2) hs
  have hgap : ((n-j : ℕ) : ℝ) ≤ a * (n:ℝ) :=
    (Nat.cast_le.mpr (show n-j ≤ ⌊a * (n:ℝ)⌋₊ by change n - ⌊a * (n:ℝ)⌋₊ ≤ j at hj; omega)).trans
      (Nat.floor_le (mul_nonneg h₀ (Nat.cast_nonneg _)))
  have hu : 2*(n-j) ≤ n := by
    have hi : (2:ℝ) * ((n-j : ℕ) : ℝ) ≤ n := by
      linarith only [hgap,mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg n : (0:ℝ) ≤ n)]
    exact_mod_cast hi
  exact ⟨(show T ≤ j by omega).trans (Nat.lt_two_pow_self (n := j)).le,hgap⟩

theorem linear_history {R : ℕ} {p : ℝ} (hp : 1 ≤ p) (hM : 0 < M)
    (h : Charge.Regular (X betaChi) p M R) :
    Charge.Regular (X betaChi) 1 M R := by
  intro t ht ht'
  have hb : betaChi ∈ Set.Ioc (0:ℝ) betaChi := ⟨betaChi_pos,le_rfl⟩
  have hs : 0 < (R:ℝ) := Nat.cast_pos.mpr (ht.trans ht')
  have ht₀ : 0 < (t:ℝ) := Nat.cast_pos.mpr ht
  exact (h t ht ht').trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge (div_pos ht₀ hs)
      ((div_le_one hs).mpr (Nat.cast_le.mpr ht')) hp) hM.le) (positive hb R).le)

end Delay

theorem gaps_of_regular (hδ : 0 < δ) (ha : 12*a ≤ δ) (ha' : a ≤ 1/2) (h₀ : 0 ≤ a)
    (hl : 4 ≤ l) (hM : 0 < M) :
    ∀ᶠ L : ℕ in atTop,
      ∀ B : ℕ, 6 ≤ B → 54 * slidingConstant * Weak.Lower.expense ≤ B →
      ∀ ξ : ℝ, 0 < ξ → ξ * (127:ℝ)^3 ≤ portion B/8 →
      ∀ H : ℕ → ℝ, (∀ k, 0 < H k) →
      ∃ d : ℕ → ℕ, ∀ᶠ s : ℕ in atTop, Record l s δ → ∀ k j : ℕ,
        j+d k ≤ Nat.log 2 s → Nat.log 2 s - ⌊a * (Nat.log 2 s : ℝ)⌋₊ ≤ j →
        ∀ p : ℝ, 1 ≤ p → Charge.Regular (X betaChi) p M (2^j) →
        ∃ᶠ P : Side in atTop, ¬ Labels P ξ (H k) s (2^j) l L B := by
  obtain ⟨c,hc,T,_,hi⟩ := Remote.inner_of_regular hM
  obtain ⟨L₀,hL₀,he⟩ := Remote.enlargement hc
  let β : Band := ⟨betaChi,half_le_self betaChi_pos.le,le_rfl⟩
  filter_upwards [eventually_ge_atTop L₀, eventually_gt_atTop l] with L hL hl'
    B hB hC ξ hξ hu H hH
  obtain ⟨d,hd⟩ := gaps_of_delays hδ ha hl (hL₀.trans hL) hl' hB hC hc
    (he L hL β) hξ hu H hH
  refine ⟨d,?_⟩
  filter_upwards [hd,Delay.interior ha' h₀ T] with s hs hs' hr k j hj hj' p hp hm
  obtain ⟨hT,hgap⟩ := hs' j hj'
  exact hs hr k j hj hgap (hi β _ hT (Delay.linear_history hp hM hm))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Region
