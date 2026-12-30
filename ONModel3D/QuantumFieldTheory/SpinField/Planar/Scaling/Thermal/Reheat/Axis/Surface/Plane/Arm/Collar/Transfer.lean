module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Collar.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Buffer.Outside
import Mathlib.Tactic.Linarith

/-! Pass from a retained digit record to the full thermal sample.
Only the tail estimate at the requested tolerance is used. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Collar

open Filter MeasureTheory UniqueCFT.Entropy Finset StatisticalMechanics.PhaseDiagram
open Equator.Loop.Time.Light.Wave (restrictBits)
open Equator.Plane (data block layer block_mono block_sdiff)
open Recovery.Plane.Arm.Collar (extension_price extension)
open scoped Classical Topology
local notation "Pattern" => UniqueCFT.Entropy.Pattern
local notation "mass" => UniqueCFT.Entropy.weight

variable (β : Length.Band)

theorem digit_variation
    (M : Finset Sweep.Site) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ k : ℕ,
      (∑ p : Pattern (block k M), |mass (data (Surface.sample β n)) p - mass (data (XY.freeState β)) p|) ≤ ε := by
  filter_upwards [Opening.Buffer.eventually_digits β M hε] with n hn
  intro k
  let p := fun w : Pattern (block k M) => mass (data (Surface.sample β n)) w
  let q := fun w : Pattern (block k M) => mass (data (XY.freeState β)) w
  let f := fun w => if 0 ≤ p w - q w then (1:ℝ) else -1
  have h := (abs_le.mp (hn k f (by intro w; unfold f; split <;> norm_num))).2
  rw [← sum_sub_distrib] at h
  apply le_trans _ h
  refine sum_le_sum fun w _ => ?_
  change |p w - q w| ≤ p w * f w - q w * f w
  rw [← sub_mul]
  unfold f
  split
  · rename_i h
    rw [abs_of_nonneg h,mul_one]
  · rename_i h
    rw [abs_of_neg (lt_of_not_ge h),mul_neg_one]

/-- First fix a sufficiently large retained layer. Then enlarge the
actual free box and refine its digits. The retained approximation may
be chosen after the digit depth has been fixed. -/
theorem transfer
    (A : Finset Sweep.Site) {ε : ℝ} (hε : 0 < ε) (htail : Opening.Buffer.Tail β A (ε^2)) :
    ∀ᶠ l in atTop, A ⊆ layer l ∧ ∀ᶠ n in atTop, layer l ⊆ layer n ∧
      ∀ᶠ k in atTop, ∀ (hb : block k (layer l) ⊆ block k (layer n))
        (v : Pattern (block k (layer l)) → ℝ),
      (∑ w : Pattern (block k (layer n)), |mass (data (Surface.sample β n)) w -
        v (restrictBits hb w) * extension (data (Surface.sample β n)) (block k A) hb w|) ≤
        3 * ε + ∑ b : Pattern (block k (layer l)), |mass (data (XY.freeState β)) b - v b| := by
  filter_upwards [htail] with l hl
  refine ⟨hl.1, ?_⟩
  filter_upwards [hl.2, digit_variation β (layer l) hε] with n hn hvar
  refine ⟨hn.1, ?_⟩
  filter_upwards [hn.2] with k hk hb v
  rw [block_sdiff,block_sdiff] at hk
  have hr := Real.sqrt_le_sqrt hk
  rw [Real.sqrt_sq hε.le] at hr
  refine (extension_price _ (block_mono le_rfl hl.1) hb (mass (data (XY.freeState β))) v).trans
    (add_le_add ?_ le_rfl)
  linarith only [hr,hvar k]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Collar
