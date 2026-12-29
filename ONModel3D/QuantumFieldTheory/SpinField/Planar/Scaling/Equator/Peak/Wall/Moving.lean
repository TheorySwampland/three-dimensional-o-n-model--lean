module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Change.Ward
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Cover.Layout
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Signal

/-! # Read the divergence on a nearby physical wall

The prediction at the second time uses the original tensor at the first
time. Changing the table costs less than any lower-power wall error,
uniformly on every fixed logarithmic interval. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Wall

open Critical Filter Stress.Fixed Stress.Fixed.Construction
open Selection Selection.Observation.Estimate Selection.Observation.Estimate.Discrete
open Discrete.Cover (Sizes levels region blocks pack horizon band interval interval_pos)
open Ward (ChangeBound)
open Speed (spacing error)
open scoped Topology

variable {α κ ξ β t₀ L : ℝ} {V : ℝ → Raw}

private theorem occupied {a : Spacing} {u h : ℝ} {m : ℕ} (p : Sizes a u h m) :
    (levels a m (horizon a u)).Nonempty := by
  have hm := p.cells
  have hl := p.word_room
  have hu := p.outer
  let z : Site := fun _ => m
  have hz : ‖z‖ = (m:ℝ) := by
    simp [z,pi_norm_const]
  have hmem : z ∈ region m (horizon a u) := by
    rw [region,Finset.mem_sdiff,mem_box_norm,mem_box_norm,hz]
    exact ⟨by exact_mod_cast (show m ≤ 3 * horizon a u by omega),
      not_le.mpr (by exact_mod_cast (show m - 1 < m by omega))⟩
  let j := Cover.axis.symm 0
  exact ⟨pack (band a z,j),Finset.mem_image_of_mem _ (Finset.mem_product.mpr
    ⟨Finset.mem_image_of_mem _ hmem,Finset.mem_univ j⟩)⟩

/-- In a fixed time window the choice of mesh can be changed on the
target wall at a cost smaller than the error used to detect a peak. -/
theorem change_on_window (hα : 0 < α) (hκ : 0 < κ) (hβ : 0 < β) (hβξ : β < ξ)
    (hξ : ξ < 1) (hδ : ξ < 1/200 * (α/20) * κ)
    (hc : ChangeBound V t₀ α κ ξ) (L : ℝ) :
    ∀ᶠ t in atTop, ∀ s ≥ t₀, |s - t| ≤ L →
      price (V t - V s) s ≤ error β t := by
  have hξ₀ := hβ.trans hβξ
  obtain ⟨ε,B,hε,hB,hw⟩ := hc 1 one_pos L
  filter_upwards [hw,Cover.eventually_sizes hξ₀ hξ one_pos one_pos le_rfl,
    report_power_le (reportScale_bound hα hκ) hε hδ (1+B),
    Speed.error_rpow_le hβξ one_pos] with t ht hs hp he
  obtain ⟨j,hj⟩ := occupied hs
  intro s hst hL
  refine (ht j hj s hst (hL.trans (le_add_of_nonneg_left
    (mul_nonneg (Nat.cast_nonneg _) interval_pos.le)))).trans ?_
  rw [changeError,Real.rpow_neg (Speed.error_pos _ _).le,← div_eq_mul_inv,
    div_le_iff₀ (Real.rpow_pos_of_pos (Speed.error_pos _ _) B)]
  rw [Real.rpow_add (Speed.error_pos _ _),Real.rpow_one] at hp
  rw [Real.rpow_one] at he
  exact hp.trans (mul_le_mul_of_nonneg_right he (Real.rpow_nonneg (Speed.error_pos _ _).le _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Wall
end
