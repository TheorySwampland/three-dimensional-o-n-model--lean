module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Flow.Compose
import Mathlib.Tactic

/-! Logarithms parametrize strictly positive multipliers of the initial
edge strengths. This chart works unchanged for any zero initial strength. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Flow

open Moderate.Exchange (tableGain)
open Arrow (mean slope cov load total scale)

variable {V E : Type} {J : E → ℝ}

def scaled (J r : E → ℝ) (i : E) := J i * Real.exp (r i)

theorem scaled_nonneg (hJ : 0 ≤ J) (r : E → ℝ) (i : E) : 0 ≤ scaled J r i :=
  mul_nonneg (hJ i) (Real.exp_pos _).le

variable [DecidableEq E]

theorem scaled_update (J r : E → ℝ) (i : E) (x : ℝ) :
    scaled J (Function.update r i x) =
      scale (scaled J r) (Pi.single i 1) (x - r i) := by
  funext j
  by_cases he : j = i
  · subst j
    simp only [scaled, scale, Function.update_self, Pi.single_eq_same, mul_one,
      mul_assoc, ← Real.exp_add, add_sub_cancel]
  simp [scaled, scale, he]

private theorem coordinate {F : (E → ℝ) → ℝ} {r : E → ℝ} {i : E} {d : ℝ}
    (h : HasDerivAt (fun z => F (scale (scaled J r) (Pi.single i 1) z)) d 0) :
    HasDerivAt (fun z => F (scaled J (Function.update r i z))) d (r i) := by
  let g := fun z : ℝ => z - r i
  have he : HasDerivAt (fun z => F (scale (scaled J r) (Pi.single i 1) z)) d
      (g (r i)) := by unfold g; rwa [sub_self]
  simp_rw [scaled_update]
  have hp : HasDerivAt (fun z : ℝ => z-r i) 1 (r i) := (hasDerivAt_id' _).sub_const _
  exact (he.comp (r i) hp).congr_deriv (mul_one d)

variable [Fintype V] [Fintype E] [DecidableEq V]

theorem partial_pressure (u v : E → V) (hJ : 0 ≤ J) (t : E → ℝ) (i : E) (r : E → ℝ) :
    HasDerivAt (fun z => tableGain u v (scaled J (Function.update r i z)) t 1)
      (slope u v (scaled J r) t i) (r i) :=
  coordinate (F := fun A => tableGain u v A t 1)
    (Arrow.deriv_gain_zero u v (scaled_nonneg hJ r) t i)

theorem partial_count (u v : E → V) (hJ : 0 ≤ J) (t : E → ℝ) (e i : E) (r : E → ℝ) :
    HasDerivAt (fun z => mean u v (scaled J (Function.update r i z)) t e)
      (cov u v (scaled J r) t (fun m => total m e) (load (Pi.single i 1))) (r i) := by
  refine coordinate (F := fun A => mean u v A t e) ?_
  simpa only [Arrow.scale_zero] using
    Arrow.deriv_mean u v (scaled_nonneg hJ r) t (Pi.single i 1) 0 e

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Flow
end
