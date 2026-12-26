module

public import ONModel3D.StatisticalMechanics.Cylinder.Shape.Layer
import Mathlib.Tactic

/-! A one-sided second moment test for closeness of two stationary layer averages. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Shape

open Filter Real
open scoped Topology

variable {N L : ℕ+} {β ρ p c : ℝ} {r : ℕ}
open MeasureTheory
open Direction (layerMean)
open Stationary (law pair)

variable {a J t ε : ℝ} {m : ℕ}

theorem pointwise (ε : ℝ) (ht : 0 < t) (z : Layer N L × Layer N L) :
    ‖layerMean z.1‖^2 ≤ (close N L ε t).indicator (1 : Layer N L × Layer N L → ℝ) z +
      ε^2 + ‖layerMean z.1 - layerMean z.2‖^2 / t^2 := by
  classical
  have h1 : ‖layerMean z.1‖ ^ 2 ≤ 1 :=
    (pow_le_pow_left₀ (norm_nonneg _) (Direction.mean_norm z.1) 2).trans_eq (one_pow _)
  have hn := div_nonneg (sq_nonneg ‖layerMean z.1 - layerMean z.2‖) (sq_nonneg t)
  by_cases hx : z ∈ close N L ε t
  · rw [Set.indicator_of_mem hx, Pi.one_apply]
    linarith only [h1, hn, sq_nonneg ε]
  rw [Set.indicator_of_notMem hx]
  rcases lt_or_ge ‖layerMean z.1‖ ε with he|he
  · exact (pow_le_pow_left₀ (norm_nonneg _) he.le 2).trans (by linarith only [hn])
  have hu : t ≤ ‖layerMean z.1 - layerMean z.2‖ :=
    (lt_of_not_ge fun h => hx ⟨he,h⟩).le
  have hd := (one_le_div (pow_pos ht 2)).mpr (pow_le_pow_left₀ ht.le hu 2)
  linarith only [hd, h1, sq_nonneg ε]

theorem mass_le (N L : ℕ+) (β : ℝ) (hm : 0 < m) (ε : ℝ) (ht : 0 < t) :
    mass N L β ≤ (pair N L β m).real (close N L ε t) + ε^2 + jump N L β m / t^2 := by
  have := Stationary.pair_probability N L β hm
  have h := Direction.continuous_mean (N := N) (L := L)
  have hf : Integrable (fun z => ‖layerMean z.1‖ ^ 2) (pair N L β m) :=
    FixedCenter.Large.Charge.integrable_of_continuous _ ((h.comp continuous_fst).norm.pow 2)
  have hg : Integrable (fun z => ‖layerMean z.1 - layerMean z.2‖ ^ 2) (pair N L β m) :=
    FixedCenter.Large.Charge.integrable_of_continuous _
      (((h.comp continuous_fst).sub (h.comp continuous_snd)).norm.pow 2)
  have hi : Integrable ((close N L ε t).indicator (1 : Layer N L × Layer N L → ℝ))
      (pair N L β m) := (integrable_const (1:ℝ)).indicator (measurable_close N L ε t)
  have hc : Integrable (fun _ => ε^2) (pair N L β m) := integrable_const _
  have hh := integral_mono hf ((hi.fun_add hc).fun_add (hg.div_const (t^2))) (pointwise ε ht)
  rw [first N L β hm, integral_add (hi.fun_add hc) (hg.div_const _), integral_add hi hc,
    integral_indicator_one (measurable_close N L ε t), integral_const, probReal_univ,
    one_smul, integral_div] at hh
  exact hh

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Shape
end
