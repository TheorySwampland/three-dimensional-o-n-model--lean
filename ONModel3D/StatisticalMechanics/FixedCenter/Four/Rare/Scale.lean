module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Rare.Definition
import Mathlib.Tactic

/-! A square-root logarithmic cutoff turns the common Gaussian decay into
a sixtieth power. One spare power absorbs the fixed prefactor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Rare

open MeasureTheory Finset Filter Four.Stream
open Leaf (Side)
open Five.Angular (Flow)
open scoped Topology

variable {N : ℕ+} {V E : Type} {m : ℕ} {β Δ b C K R d : ℝ}
  {ω : World N V E m} {e : E}

theorem D_le (hβ : 0 < β) (hd : D β ≤ d) :
    61 ≤ decay β * d^2 := by
  have he := pow_le_pow_left₀ (D_pos hβ).le hd 2
  rw [D,Real.sq_sqrt (div_nonneg (by norm_num) (decay_pos hβ).le)] at he
  rw [mul_comm]
  exact (div_le_iff₀ (decay_pos hβ)).mp he

theorem pow_le (hβ : 0 < β) (hd : D β ≤ d) {v : ℝ} (hv : 0 < v)
    (hc : constant β ≤ Real.log (2/v)) :
    constant β * Real.exp (-(decay β) * (d * Real.sqrt (Real.log (2/v)))^2) ≤ v^60 := by
  let L := Real.log (2/v)
  have hl : 0 ≤ L := (constant_pos hβ).le.trans hc
  have hu : constant β ≤ Real.exp L := hc.trans
    ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp L))
  have he : L + -(decay β) * (d * Real.sqrt L)^2 ≤ ((60:ℕ):ℝ) * (-L) := by
    rw [mul_pow,Real.sq_sqrt hl]
    push_cast
    linarith only [mul_le_mul_of_nonneg_right (D_le hβ hd) hl]
  refine (mul_le_mul_of_nonneg_right hu (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add]
  refine (Real.exp_le_exp.mpr he).trans ?_
  rw [Real.exp_natCast_mul, Real.exp_neg,Real.exp_log (by positivity : 0 < 2/v),inv_div]
  exact pow_le_pow_left₀ (by positivity) (half_le_self hv.le) _

theorem eventually_le (hβ : 0 < β) (hd : D β ≤ d) :
    ∀ᶠ v : ℝ in 𝓝[>] 0,
      constant β * Real.exp (-(decay β) * (d * Real.sqrt (Real.log (2/v)))^2) ≤ v^60 := by
  filter_upwards [self_mem_nhdsWithin, Outside.eventually_large (constant β)] with v hv hc
  exact pow_le hβ hd hv hc

theorem exists_D (hβ : 0 < β) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ v : ℝ in 𝓝[>] 0,
      constant β * Real.exp (-(decay β) * (d * Real.sqrt (Real.log (2/v)))^2) ≤ v^60 :=
  ⟨D β,D_pos hβ,eventually_le hβ le_rfl⟩

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Rare
end
