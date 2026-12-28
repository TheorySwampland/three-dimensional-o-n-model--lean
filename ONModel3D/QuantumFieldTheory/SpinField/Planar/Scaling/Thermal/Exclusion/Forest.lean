module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Definition
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Passing to all orders in the single-wall thermal series of
`xy-cft/dose/wall.md`. The coefficients include the factorials, the
dose and the vacuum subtraction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion

open Filter
open scoped Topology

/-- The all-order forest bound at one fixed dose. -/
def majorant (C c : ℝ) (k : ℕ) : ℝ :=
  C ^ (k + 1) * (1 + (k : ℝ)) ^ (-(c * k))

theorem summable_majorant {C c : ℝ} (hC : 0 < C) (hc : 0 < c) :
    Summable (majorant C c) := by
  have ht : Tendsto (fun k : ℕ => (1 + (k : ℝ)) ^ c) atTop atTop :=
    (tendsto_rpow_atTop hc).comp (tendsto_atTop_add_const_left _ 1 tendsto_natCast_atTop_atTop)
  have hs := summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  refine (hs.mul_left C).of_norm_bounded_eventually_nat ?_
  filter_upwards [ht.eventually (eventually_ge_atTop (2 * C))] with k hk
  have hr : C / (1 + (k : ℝ)) ^ c ≤ 1 / 2 :=
    (div_le_iff₀ (by positivity)).mpr (by linarith only [hk])
  unfold majorant
  rw [Real.norm_of_nonneg (by positivity), Real.rpow_neg (by positivity),
    Real.rpow_mul_natCast (by positivity), pow_succ', mul_assoc, ← div_eq_mul_inv, ← div_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hr _) hC.le

variable {ι : Type*} {l : Filter ι} {f : ι → ℕ → ℝ} {R : ι → ℝ}

/-- The compensated partition function only needs a positive lower
bound. Both it and the forest constants can depend on the fixed dose. -/
structure Forest (l : Filter ι) (f : ι → ℕ → ℝ) (R : ι → ℝ) : Prop where
  bound : ∃ C > (0 : ℝ), ∃ c > (0 : ℝ), ∀ᶠ i in l, ∀ k, ‖f i k‖ ≤ majorant C c k
  ratio : ∃ r > (0 : ℝ), ∀ᶠ i in l, ∃ D ≥ r, D * R i = ∑' k, f i k

/-- Take the individual coefficient limits before summing and dividing
by the real partition function. -/
theorem Forest.vanish (h : Forest l f R)
    (hc : ∀ k, Tendsto (fun i => f i k) l (𝓝 0)) :
    Tendsto R l (𝓝 0) := by
  obtain ⟨C, hC, c, hc', hb⟩ := h.bound
  obtain ⟨r, hr, hD⟩ := h.ratio
  have hs : Tendsto (fun i => ∑' k, f i k) l (𝓝 0) := by
    simpa only [tsum_zero] using tendsto_tsum_of_dominated_convergence
      (f := f) (g := fun _ => 0) (summable_majorant hC hc') hc hb
  have ht : Tendsto (fun i => |∑' k, f i k| / r) l (𝓝 0) := by
    simpa only [abs_zero, zero_div] using hs.abs.div_const r
  rw [tendsto_zero_iff_abs_tendsto_zero]
  refine squeeze_zero' (.of_forall fun i => abs_nonneg _) ?_ ht
  filter_upwards [hD] with i hi
  obtain ⟨D, hd, he⟩ := hi
  rw [← he, abs_mul, abs_of_pos (hr.trans_le hd), le_div_iff₀' hr]
  exact mul_le_mul_of_nonneg_right hd (abs_nonneg _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion
