module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Chain.Measurable
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Chain.Polar
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Chain.Leaf
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Chain.Balance

/-! Finite angular records. Tilting the original angular law is
identical to tilting the terminal arrows by their signed currents. -/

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
  {k : Side E → ℝ} {c : Side E × Fin m → ℝ}

open Large.Plane (tableWeight)

theorem ratio_pos (u v : E → V) (hk : 0 ≤ k) (hc : 0 ≤ c) (t : E → ℝ) :
    0 < ratio u v k c t := one_pos.trans_le (one_le_ratio u v hk hc t)

theorem gain_nonneg (u v : E → V) (hk : 0 ≤ k) (hc : 0 ≤ c) (t : E → ℝ) :
    0 ≤ gain u v k c t := Real.log_nonneg (one_le_ratio u v hk hc t)

theorem hasSum_tilt (u v : E → V) (k : Side E → ℝ) (hc : 0 ≤ c) (t : E → ℝ) :
    HasSum (fun n => law u v k c 0 n * Real.exp (offset t n)) (ratio u v k c t) := by
  rw [ratio_eq u v k hc]
  refine ((hasSum_normal u v k c t).div_const (partition u v k c 0)).congr_fun fun n => ?_
  rw [law, normal_tilt u v k c t, div_mul_eq_mul_div]

theorem law_tilt (u v : E → V) (hk : 0 ≤ k) (hc : 0 ≤ c) (t : E → ℝ)
    (n : Flow (Side E)) :
    ratio u v k c t * law u v k c t n = law u v k c 0 n * Real.exp (offset t n) := by
  rw [ratio_eq u v k hc, law, law, normal_tilt u v k c t, div_mul_eq_mul_div,
    div_mul_eq_mul_div, mul_div_cancel₀ _ (partition_pos u v hk hc t).ne']

theorem integral_tableWeight (u v : E → V) (hk : 0 ≤ k) (hc : 0 ≤ c) (t : E → ℝ) :
    (∫ x, tableWeight (χ u v) (strength k c) (bias t) x ∂XY.product (Vertex V E m)) =
      (Z u v k c t : ℂ) :=
  Complex.ext rfl (Large.Plane.tablePartition_im _ (strength_nonneg hk hc) _)

theorem integral_ratio (u v : E → V) (hk : 0 ≤ k) (hc : 0 ≤ c) (t : E → ℝ) :
    (∫ x, (ratio u v k c t : ℂ) * tableWeight (χ u v) (strength k c) (bias 0) x
        ∂XY.product (Vertex V E m)) =
      ∫ x, tableWeight (χ u v) (strength k c) (bias t) x ∂XY.product (Vertex V E m) := by
  rw [integral_const_mul, integral_tableWeight u v hk hc, integral_tableWeight u v hk hc,
    ← Complex.ofReal_mul, ratio, div_mul_cancel₀ _ (Z_pos u v hk hc _).ne']

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Chain
end
