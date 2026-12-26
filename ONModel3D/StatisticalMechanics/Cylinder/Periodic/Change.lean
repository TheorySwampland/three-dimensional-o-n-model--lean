module

public import ONModel3D.StatisticalMechanics.Cylinder.Periodic.Prior
import Mathlib.Tactic

/-! The product of the two stationary wave densities cancels all four
endpoint factors of the transition densities. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Periodic

open MeasureTheory
open Stationary (wave P)

variable {N L : ℕ+} {m k : ℕ} {β : ℝ}

theorem density_eq (β : ℝ) (m k : ℕ) (z : Layer N L × Layer N L) :
    priorDensity β m k z = (wave N L β z.1 ^ 2 * wave N L β z.2 ^ 2) *
      stationaryDensity β m k z := by
  obtain ⟨x,y⟩ := z
  simp only [priorDensity,stationaryDensity,← Stationary.P_eq,Spectral.theta,pow_add,
    div_div_eq_mul_div]
  ring

theorem continuous_stationaryDensity (N L : ℕ+) (β : ℝ) (m k : ℕ) :
    Continuous (stationaryDensity (N := N) (L := L) β m k) :=
  ((Stationary.continuous_P N L β m).mul (Stationary.continuous_P N L β k)).div_const _

theorem stationaryDensity_pos (hβ : 0 ≤ β) (hm : 0 < m) (hk : 0 < k)
    (z : Layer N L × Layer N L) : 0 < stationaryDensity β m k z :=
  div_pos (mul_pos (Stationary.P_pos _ _ _ _) (Stationary.P_pos _ _ _ _))
    (div_pos (partition_pos N L hβ (by omega)) (pow_pos (Vacuum.lead_pos _ _ _) _))

theorem density_change (N L : ℕ+) (β : ℝ) (m k : ℕ) :
    ((Vacuum.law N L).prod (Vacuum.law N L)).withDensity
        (fun z => ENNReal.ofReal (priorDensity β m k z)) =
      (Facing.independent N L β).withDensity
        (fun z => ENNReal.ofReal (stationaryDensity β m k z)) := by
  have hw : Measurable fun x => ENNReal.ofReal (wave N L β x ^ 2) :=
    ((wave N L β).continuous.pow 2).measurable.ennreal_ofReal
  have hm : Measurable fun z : Layer N L × Layer N L =>
      ENNReal.ofReal (wave N L β z.1 ^ 2) * ENNReal.ofReal (wave N L β z.2 ^ 2) :=
    (hw.comp measurable_fst).mul (hw.comp measurable_snd)
  have hd := (continuous_stationaryDensity N L β m k).measurable.ennreal_ofReal
  rw [Facing.independent,Stationary.law,prod_withDensity hw hw,
    ← withDensity_mul _ hm hd]
  congr 1
  funext z
  rw [Pi.mul_apply,density_eq,ENNReal.ofReal_mul (mul_nonneg (sq_nonneg _) (sq_nonneg _)),
    ENNReal.ofReal_mul (sq_nonneg _)]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Periodic
end
