module

public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Iteration.Growth
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Surface
import Mathlib.Tactic

/-! A fixed number of blocks rules out an inner mass above 1/n.
At large n the crossing cost is bounded by n^4, so each block of
n + n^5 layers multiplies the excess over the error by at least n. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Iteration

open Filter Finset
open PhaseDiagram.Pressure (box_card)

variable {n : ℕ} {β : ℝ}

private theorem inside (hn : 64 ≤ n) : 2*n + 1 + 29*(n + n^5) ≤ n^8 := by
  have hl : n ≤ n^5 := le_self_pow₀ (by omega) (by decide)
  have hm := Nat.mul_le_mul_left (n^5) hn
  refine le_trans ?_ (Nat.pow_le_pow_right (by omega : 0 < n) (by decide : 6 ≤ 8))
  rw [pow_succ n 5]
  omega

private theorem outside (hn : 64 ≤ n) : ((box (n^8)).card:ℝ) < (n:ℝ)^27 := by
  have h₁ : 1 ≤ n^8 := one_le_pow₀ (by omega)
  have h₂ : 2*n^8 + 1 < n^9 := by
    rw [pow_succ n 8]
    have := Nat.mul_le_mul_left (n^8) hn
    omega
  rw [box_card]
  exact_mod_cast (Nat.pow_lt_pow_left h₂ (by decide : 3 ≠ 0)).trans_eq (pow_mul n 9 3).symm

private theorem cost (hn : (1:ℝ) ≤ n) (hβ : 0 < β) (hb : 3000*β ≤ n) :
    ((box (2*n)).card:ℝ) * 24 * β ≤ (n:ℝ)^4 := by
  rw [box_card]
  push_cast
  calc
    _ ≤ (5*(n:ℝ))^3 * 24 * β := by gcongr; linarith only [hn]
    _ = (n:ℝ)^3 * (3000*β) := by ring
    _ ≤ (n:ℝ)^3 * n := mul_le_mul_of_nonneg_left hb (by positivity)
    _ = _ := (pow_succ _ 3).symm

theorem bound (hβ : 0 < β) :
    ∀ᶠ n : ℕ in atTop, ∀ u : ℕ → ℝ, (∀ t, 0 ≤ u t) → Monotone u →
      u (n^8) ≤ ((box (n^8)).card:ℝ) →
      (∀ r : ℕ, n ≤ r → r < n^8 →
        u (r-n) ≤ ((box (2*n)).card:ℝ) * 24 * β * (u (r+1) - u r) + 1/(n:ℝ)^2) →
      u (2*n + 1) ≤ 1/(n:ℝ) := by
  filter_upwards [eventually_ge_atTop 64,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (3000*β)]
    with n hn hb u _ hu hv hr
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
  have hp : 0 < (n:ℝ) := zero_lt_two.trans_le hn'
  by_contra! hi
  have hi' : 1/(n:ℝ)^2 + 1/(n:ℝ)^2 ≤ u (2*n + 1) := by
    refine le_trans ?_ hi.le
    field_simp
    linarith only [hn']
  have h := growth (by omega : 0 < n) (cost (one_le_two.trans hn') hβ hb)
    hu hr (by positivity) hi' 29 (inside hn)
  have he : (n:ℝ)^29 * (1/(n:ℝ)^2) = (n:ℝ)^27 := by field_simp
  rw [he] at h
  exact (outside hn).not_ge (h.trans ((sub_le_self _ (by positivity)).trans
    ((hu (inside hn)).trans hv)))

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Iteration
