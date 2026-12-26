module

public import ONModel3D.StatisticalMechanics.Cylinder.Shape.Layer
public import ONModel3D.StatisticalMechanics.Cylinder.Affinity.Kernel
import Mathlib.Tactic

/-! Projection of the opposite-slice density onto its first layer dominates the vacuum law up to the heat trace. -/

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
open Facing (independent)
open Stationary (P)

variable {A : Set (Layer N L)}

theorem row_integral (β : ℝ) (hm : 0 < m) (hA : MeasurableSet A) :
    (∫ z in Prod.fst ⁻¹' A, P N L β m z.1 z.2 ∂independent N L β) = (law N L β).real A := by
  classical
  have h₁ : (pair N L β m).real (Prod.fst ⁻¹' A) = (law N L β).real A := by
    rw [measureReal_def, ← Measure.map_apply measurable_fst hA, Stationary.map_fst N L β hm]
    rfl
  have h₂ : MeasurableSet (Prod.fst ⁻¹' A : Set (Layer N L × Layer N L)) := measurable_fst hA
  rw [← h₁, ← integral_indicator_one h₂, Stationary.integral_pair, ← integral_indicator h₂]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  by_cases hz : z.1 ∈ A <;> simp [hz]

theorem slice_row_le (β : ℝ) (hm : 0 < m) (hA : MeasurableSet A) :
    (law N L β).real A ≤ ∫ z in Prod.fst ⁻¹' A, P N L β m z.1 z.2 ^ 2 ∂independent N L β := by
  have h₁ : (independent N L β).real (Prod.fst ⁻¹' A) = (law N L β).real A := by
    rw [measureReal_def, ← Measure.fst_apply hA, Measure.fst_prod]
    rfl
  have hi : IntegrableOn (fun z => P N L β m z.1 z.2) (Prod.fst ⁻¹' A) (independent N L β) :=
    (FixedCenter.Large.Charge.integrable_of_continuous _ (Stationary.continuous_P N L β m)).integrableOn
  have hj : IntegrableOn (fun z => P N L β m z.1 z.2 ^ 2) (Prod.fst ⁻¹' A) (independent N L β) :=
    (FixedCenter.Large.Charge.integrable_of_continuous _
      ((Stationary.continuous_P N L β m).pow 2)).integrableOn
  have hc : IntegrableOn (fun _ => (1:ℝ)) (Prod.fst ⁻¹' A) (independent N L β) := integrable_const _
  have h₂ := integral_mono (hi.const_mul 2) (hj.fun_add hc) (fun z => by
    dsimp only
    linarith only [sq_nonneg (P N L β m z.1 z.2 - 1)])
  rw [integral_const_mul, row_integral β hm hA, integral_add hj hc, setIntegral_const, h₁,
    smul_eq_mul, mul_one] at h₂
  linarith only [h₂]

theorem slice_le (hβ : 0 ≤ β) (hL : Even L.val) (hr : 0 < r) (hA : MeasurableSet A) :
    (law N L β).real A ≤ theta N L β r *
      ∫ z in Prod.fst ⁻¹' A, Affinity.U N L β r z ^ 2 ∂independent N L β := by
  have ht := theta_pos N hβ hL hr
  refine (slice_row_le β (Affinity.half_pos hL hr) hA).trans_eq ?_
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  change _ = theta N L β r * (P N L β (Affinity.half L r) z.1 z.2 / √(theta N L β r))^2
  rw [div_pow, Real.sq_sqrt ht.le, mul_div_cancel₀ _ ht.ne']

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Shape
end
