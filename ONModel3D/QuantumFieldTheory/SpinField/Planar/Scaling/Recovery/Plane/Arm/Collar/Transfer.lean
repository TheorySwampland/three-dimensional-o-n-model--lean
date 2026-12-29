module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Collar.Extension
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Hole.Remote
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Hole.Volume
import Mathlib.Tactic.Linarith

/-! # Uniform transfer from the retained layer to finite samples -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Collar

open Critical Filter MeasureTheory UniqueCFT.Entropy
open Scaling.Equator.Loop.Time.Light (Index Patch)
open Scaling.Equator.Loop.Time.Light.Wave (rest)
open Scaling.Equator.Plane (Bit data sample)
open scoped Classical Topology


open Finset StatisticalMechanics
open Scaling.Equator.Loop.Time.Light.Wave (restrictBits)
open Scaling.Equator.Prior.Square (shannon)
open Scaling.Equator.Plane (block layer block_mono block_sdiff)
open NonGaussian (betaChi)
local notation "Pattern" => UniqueCFT.Entropy.Pattern
local notation "mass" => UniqueCFT.Entropy.weight

variable {α : Type} [DecidableEq α] {X B D : Finset α}

/-- Variation on the retained digits is preserved after appending
the same conditional distribution for the distant end. -/
theorem extension_price (μ : ProbabilityMeasure (α → Bool)) (hX : X ⊆ B) (hB : B ⊆ D)
    (u v : Pattern B → ℝ) :
    (∑ w : Pattern D, |mass μ w - v (restrictBits hB w) * extension μ X hB w|) ≤
      2 * Real.sqrt (cmi (shannon μ) X (B \ X) (D \ B)) +
        (∑ b, |mass μ b - u b|) + ∑ b, |u b - v b| := by
  let E := extension μ X hB
  calc
    _ ≤ ∑ w : Pattern D, (|mass μ w - mass μ (restrictBits hB w) * E w| +
        |mass μ (restrictBits hB w) - u (restrictBits hB w)| * E w +
        |u (restrictBits hB w) - v (restrictBits hB w)| * E w) := by
      refine sum_le_sum fun w _ => ?_
      let b := restrictBits hB w
      have h₁ := abs_sub_le (mass μ w) (u b * E w) (v b * E w)
      have h₂ := abs_sub_le (mass μ w) (mass μ b * E w) (u b * E w)
      rw [← sub_mul,abs_mul,abs_of_nonneg (show 0 ≤ E w from extension_nonneg μ X hB w)] at h₁ h₂
      exact h₁.trans (add_le_add h₂ le_rfl)
    _ ≤ _ := by
      rw [sum_add_distrib, sum_add_distrib]
      exact add_le_add (add_le_add (extension_error μ hX hB)
        (sum_extension μ X hB (fun b => |mass μ b - u b|)).le)
        (sum_extension μ X hB (fun b => |u b - v b|)).le

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}

theorem digit_variation (hν : IsFreeBoundaryState betaChi ν)
    (M : Finset Sweep.Site) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ k : ℕ,
      (∑ p : Pattern (block k M), |mass (data (sample n)) p - mass (data ν) p|) ≤ ε := by
  filter_upwards [Hole.Volume.eventually_digits hν M hε] with n hn
  intro k
  let p := fun w : Pattern (block k M) => mass (data (sample n)) w
  let q := fun w : Pattern (block k M) => mass (data ν) w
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
theorem transfer (hν : IsFreeBoundaryState betaChi ν)
    (A : Finset Sweep.Site) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ l in atTop, A ⊆ layer l ∧ ∀ᶠ n in atTop, layer l ⊆ layer n ∧
      ∀ᶠ k in atTop, ∀ (hb : block k (layer l) ⊆ block k (layer n))
        (v : Pattern (block k (layer l)) → ℝ),
      (∑ w : Pattern (block k (layer n)), |mass (data (sample n)) w -
        v (restrictBits hb w) * extension (data (sample n)) (block k A) hb w|) ≤
        3 * ε + ∑ b : Pattern (block k (layer l)), |mass (data ν) b - v b| := by
  filter_upwards [Hole.Remote.eventually_cmi hν A (sq_pos_of_pos hε)] with l hl
  refine ⟨hl.1, ?_⟩
  filter_upwards [hl.2, digit_variation hν (layer l) hε] with n hn hvar
  refine ⟨hn.1, ?_⟩
  filter_upwards [hn.2] with k hk hb v
  rw [block_sdiff,block_sdiff] at hk
  have hr := Real.sqrt_le_sqrt hk
  rw [Real.sqrt_sq hε.le] at hr
  refine (extension_price _ (block_mono le_rfl hl.1) hb (mass (data ν)) v).trans
    (add_le_add ?_ le_rfl)
  linarith only [hr,hvar k]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Collar
end
