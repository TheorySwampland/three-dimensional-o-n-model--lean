module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Ward.Flow.Chart
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Ward.Flow.Support
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! In hyperbolic coordinates the normalized Minkowski separation
depends only on the time difference. The inverse flow on a compact
window becomes a literal time shift after multiplying by the density
weight of the chart. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Ward

open Critical Metric QFTInfra.Foundation Filter
open UniqueCFT.Diamond (minkowski)
open Real (sinh cosh)
open scoped Topology

variable {v w : Point 2}

theorem diamondPoint_mem (hv : 0 < v 0) (hv' : minkowski v v = 1) (t : ℝ) :
    diamondPoint t v ∈ closedBall (0 : Point 2) 1 := by
  have hp := Real.cosh_pos t
  have ht : |sinh t| ≤ cosh t :=
    (sq_le_sq₀ (abs_nonneg _) hp.le).mp (by rw [sq_abs, Real.cosh_sq]; linarith)
  unfold minkowski at hv'
  have h₁ : |v 1| ≤ v 0 := (sq_le_sq₀ (abs_nonneg _) hv.le).mp (by
    rw [sq_abs]
    nlinarith only [hv', sq_nonneg (v 2)])
  have h₂ : |v 2| ≤ v 0 := (sq_le_sq₀ (abs_nonneg _) hv.le).mp (by
    rw [sq_abs]
    nlinarith only [hv', sq_nonneg (v 1)])
  rw [mem_closedBall, dist_zero_right, diamondPoint, norm_smul, Real.norm_eq_abs,
    abs_of_pos (diamondScale_pos hv t), diamondScale, inv_mul_le_iff₀ (add_pos hp hv),
    mul_one, pi_norm_le_iff_of_nonneg (add_pos hp hv).le]
  intro i
  rw [Real.norm_eq_abs]
  fin_cases i
  · exact ht.trans (le_add_of_nonneg_right hv.le)
  · exact h₁.trans (le_add_of_nonneg_left hp.le)
  · exact h₂.trans (le_add_of_nonneg_left hp.le)

private theorem inner_chart (t u : ℝ) (v w : Point 2) :
    minkowski (diamondPoint t v) (diamondPoint u w) =
      diamondScale t v * diamondScale u w *
        (sinh t * sinh u - v 1 * w 1 - v 2 * w 2) := by
  rw [diamondPoint, diamondPoint, UniqueCFT.Diamond.minkowski_smul,
    UniqueCFT.Diamond.minkowski_comm, UniqueCFT.Diamond.minkowski_smul]
  change diamondScale t v * (diamondScale u w *
    (sinh u * sinh t - w 1 * v 1 - w 2 * v 2)) = _
  ring

/-- Signed interval in the (+,−,−) convention. -/
theorem interval_chart (hv : 0 < v 0) (hv' : minkowski v v = 1)
    (hw : 0 < w 0) (hw' : minkowski w w = 1) (t u : ℝ) :
    minkowski (diamondPoint t v - diamondPoint u w) (diamondPoint t v - diamondPoint u w) =
      2 * diamondScale t v * diamondScale u w * (cosh (t-u) - minkowski v w) := by
  have hd (x y : Point 2) :
      minkowski (x-y) (x-y) = minkowski x x + minkowski y y - 2 * minkowski x y := by
    simp only [minkowski, Pi.sub_apply]
    ring
  have hp := add_pos (Real.cosh_pos t) hv
  have hp' := add_pos (Real.cosh_pos u) hw
  rw [hd, diamondPoint_square hv hv', diamondPoint_square hw hw', inner_chart,
    Real.cosh_sub, diamondScale, diamondScale, minkowski]
  field_simp
  ring

/-- After the density weight, hyperbolic time acts by translation on the
entire upper hyperboloid. The time interval is uniform in the spatial point. -/
theorem eventually_chart {r : ℝ} (hr : r < 1/4) :
    ∀ᶠ s in 𝓝 (0 : ℝ), ∀ (Δ : ℝ) (f : RealTest), tsupport ⇑f ⊆ closedBall 0 r →
      ∀ (t : ℝ) (v : Point 2), 0 < v 0 → minkowski v v = 1 →
        diamondScale t v ^ (3 - Δ) * flow Δ s f (diamondPoint t v) =
          diamondScale (t-s) v ^ (3 - Δ) * f (diamondPoint (t-s) v) := by
  filter_upwards [eventually_formula (isCompact_closedBall (0 : Point 2) 1) hr]
    with s hs Δ f hf t v hv hv'
  have hp := diamondScale_pos hv t
  have hp' := diamondScale_pos hv (t-s)
  rw [hs Δ f hf _ (diamondPoint_mem hv hv' t), factor_chart hv hv', point_chart hv hv',
    Real.div_rpow hp'.le hp.le, ← mul_assoc, mul_div_cancel₀ _
      (Real.rpow_pos_of_pos hp (3 - Δ)).ne']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Ward
