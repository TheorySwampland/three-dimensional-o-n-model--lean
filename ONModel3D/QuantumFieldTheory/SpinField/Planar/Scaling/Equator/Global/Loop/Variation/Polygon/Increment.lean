module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Variation.Stair.Tail
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Straight.Leakage.Logarithmic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential.Power.Endpoint
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith

/-! The angular loss is summed before the two bounded changes of
normalization. The diagonal price is logarithmic in the level. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Variation.Polygon

open MeasureTheory Real Set
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Probe.Straight.Leakage (Logarithmic)

variable {S : Finset Sweep.Site → ℝ} {b : ℕ → ℝ} {C K : ℝ}
    {f : ℕ → ℝ → ℝ} {V : ℕ → ℝ → ℝ → ℝ} {r : ℝ → ℝ}

theorem increment (hc : 0 ≤ C) (hk : 0 ≤ K) (hr : ∀ t, 0 < r t)
    (hf : ∀ t, |f 0 t| ≤ C)
    (hi : ∀ j t, |f (j+1) t - f j t| ≤ C * (1 / 2^j + Stair.tail S (b j) (r t / 2^j)))
    (ht : ∀ x : ℝ, 0 < x → ∀ J : ℕ, ∑ j ∈ Finset.range (J+1),
      Stair.tail S (b j) (x / 2^j) ≤ K * (1 + log ((J:ℝ)+1)))
    (hv : ∀ j t, |V j t t - f j t| ≤ C) :
    Logarithmic V := by
  refine ⟨C*(4+K),by positivity,fun j t => ?_⟩
  let d (i : ℕ) := f (i+1) t - f i t
  have h₁ : |f j t - f 0 t| ≤ ∑ i ∈ Finset.range (j+1), |d i| := by
    have he : (∑ i ∈ Finset.range j, d i) = f j t - f 0 t :=
      Finset.sum_range_sub (fun i => f i t) j
    rw [← he]
    exact (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (Nat.le_succ _)) (fun i _ _ => abs_nonneg _))
  have h₂ := Finset.sum_le_sum (s := Finset.range (j+1)) (fun i _ => hi i t)
  rw [← Finset.mul_sum, Finset.sum_add_distrib] at h₂
  have h₃ : (∑ i ∈ Finset.range (j+1), 1 / (2:ℝ)^i) ≤ 2 := by
    simpa only [div_pow,one_pow] using sum_geometric_two_le (j+1)
  have h₄ := mul_le_mul_of_nonneg_left (add_le_add h₃ (ht _ (hr t) j)) hc
  have he : V j t t = (V j t t - f j t) + ((f j t - f 0 t) + f 0 t) := by
    rw [sub_add_cancel,sub_add_cancel]
  have hz := mul_nonneg hc (log_nonneg
    (le_add_of_nonneg_left (Nat.cast_nonneg (α := ℝ) j)))
  refine (congrArg abs he).le.trans ((abs_add_le ..).trans ?_)
  have hm := add_le_add (hv j t)
    ((abs_add_le ..).trans (add_le_add (h₁.trans (h₂.trans h₄)) (hf t)))
  linarith only [hm,hz]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Variation.Polygon
end
