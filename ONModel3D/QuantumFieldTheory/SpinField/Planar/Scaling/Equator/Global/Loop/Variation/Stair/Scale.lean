module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Variation.Stair.Clip
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Variation.Stair.Dyadic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Choose the radius of the common corner chart to grow by a
factor four at each step. Enlarging the fixed angular offset absorbs
the chart constant, so the estimate applies from the first step. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Variation.Stair

open MeasureTheory Real Set
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep

variable {S : Finset Sweep.Site → ℝ} {M R B c C : ℝ} {q : ℤ} {d : ℕ}

def radius (c R : ℝ) (s : ℕ) := 2 * (R * 2^s) * c * 2^s

theorem shallow (hR : 0 < R) (hB : B ∈ Ioc 0 (1/16)) (hc : 1 ≤ c)
    (hd : c ≤ 2^d) (s : ℕ) :
    2 * dyadic B (2*s+d) * radius c R s ≤ R := by
  have hp := mul_le_mul_of_nonneg_right
    (show 4 * B ≤ 1 by linarith only [hB.2]) (zero_le_one.trans hc)
  have hh : 4 * B * c ≤ (2:ℝ)^d := hp.trans (by rwa [one_mul])
  have he : 2 * dyadic B (2*s+d) * radius c R s = R * ((4 * B * c) / 2^d) := by
    rw [dyadic, radius, pow_add, Nat.mul_comm 2 s, pow_mul]
    field_simp
    ring
  rw [he]
  exact mul_le_of_le_one_right hR.le ((div_le_one (by positivity)).mpr hh)

theorem block_compare (hs : StripEntropy S M) (h : Clip S c C)
    (hc : 1 ≤ c) (hC : 0 ≤ C) (hB : B ∈ Ioc 0 (1/16)) (hd : c ≤ 2^d)
    (hq : 0 ≤ q) (s : ℕ) :
    band S (dyadic B) (2*s+d) (q+s) ≤
      (∫ x in (2:ℝ)^(q+s)..2^(q+s+1), x * reading S (2^q) x) + C * (1/2:ℝ)^s := by
  let H := radius c (2^q) s
  have hn : 1 ≤ (2:ℝ)^s := one_le_pow₀ one_le_two
  have he : H = (2:ℝ)^(q+s+1) * c * 2^s := by
    rw [double, zpow_add₀ two_ne_zero, zpow_natCast]
    rfl
  have hm : 1 ≤ H := by
    rw [he]
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_zpow₀ one_le_two (by omega)) hc) hn
  have ht : (2:ℝ)^(q+s+1) ≤ H/c := by
    rw [le_div_iff₀ (zero_lt_one.trans_le hc), he]
    exact le_mul_of_one_le_right (mul_nonneg (by positivity) (zero_le_one.trans hc)) hn
  have hv := (dyadic_valid hB.1).valid (2*s+d)
  refine (h.compare hs ⟨hv.1,hv.2.trans hB.2⟩ hm (shallow (by positivity) hB hc hd s)
    (by positivity) (increase (q+s)) ht).trans (add_le_add le_rfl ?_)
  rw [he, one_div, inv_pow, ← div_eq_mul_inv]
  have hp : 0 < (2:ℝ)^(q+s+1) := by positivity
  have hcp : 0 < c := zero_lt_one.trans_le hc
  calc
    _ = C / c / (2:ℝ)^s := by field_simp
    _ ≤ _ := div_le_div_of_nonneg_right (div_le_self hC hc) (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Variation.Stair
end
