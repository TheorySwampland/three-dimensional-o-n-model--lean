module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Chain.Match
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Chain.Ratio

/-! The finite observation formula specializes exactly to the terminal
pressure, gain and ratio for the one-time leaf graph. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Chain

open Finset MeasureTheory PhaseDiagram
open Leaf (Side corner)
open Five.Angular (Flow)
open Large.Plane (tablePartition)
open scoped Classical

variable {V E : Type} {m : ℕ}

variable [Fintype V] [Fintype E]

theorem Z_leaf (u v : E → V) (α : Side E → ℝ) (t : E → ℝ) (s : ℝ) (T : Side E → ℝ) :
    Z (m := 1) u v (fun i => α i*T i) (fun a => T a.1/s) t =
      Five.Angular.Z (Leaf.src u v) (Leaf.dst V) (Leaf.strength α s T) (Leaf.bias t) 1 := by
  have he := (relabel E).hasSum_iff.mpr
    (Arrow.hasSum_atom (Leaf.src u v) (Leaf.dst V) (Leaf.strength α s T) (Leaf.bias t))
  exact (hasSum_table (χ u v)
    (strength (fun i => α i*T i) (fun a => T a.1/s) : Bond E 1 → ℝ)
    (bias t)).unique (he.congr_fun (single_sector u v α t s T))

theorem logZ_leaf (u v : E → V) (α : Side E → ℝ) (t : E → ℝ) (s : ℝ) (T : Side E → ℝ) :
    Real.log (Z (m := 1) u v (fun i => α i*T i) (fun a => T a.1/s) t) =
      Leaf.logZ u v α t s T := by
  rw [Z_leaf]
  rfl

theorem gain_leaf (u v : E → V) {α : Side E → ℝ} (ha : 0 ≤ α) (t : E → ℝ)
    {s : ℝ} (hs : 0 < s) {T : Side E → ℝ} (hT : 0 ≤ T) :
    gain (m := 1) u v (fun i => α i*T i) (fun a => T a.1/s) t = Leaf.gain u v α t s T := by
  have hp (τ : E → ℝ) : 0 < Z (m := 1) u v (fun i => α i*T i) (fun a => T a.1/s) τ :=
    Z_pos u v (fun i => mul_nonneg (ha i) (hT i)) (fun a => div_nonneg (hT a.1) hs.le) τ
  rw [gain, ratio, Real.log_div (hp t).ne' (hp 0).ne', logZ_leaf, logZ_leaf,
    Leaf.gain_eq u v ha t hs hT]

theorem ratio_leaf (u v : E → V) {α : Side E → ℝ} (ha : 0 ≤ α) (t : E → ℝ)
    {s : ℝ} (hs : 0 < s) {T : Side E → ℝ} (hT : 0 ≤ T) :
    ratio (m := 1) u v (fun i => α i*T i) (fun a => T a.1/s) t =
      Real.exp (Leaf.gain u v α t s T) := by
  rw [← gain_leaf u v ha t hs hT, gain, Real.exp_log]
  exact one_pos.trans_le (one_le_ratio u v (fun i => mul_nonneg (ha i) (hT i))
    (fun a => div_nonneg (hT a.1) hs.le) t)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Chain
end
