module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Arrow.Family
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Arrow.Ordinary
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Arrow.Joint

/-! Single-edge logarithmic derivatives, in particular the total count
difference defining the shifted slope of centerstep/strand.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Arrow

open Finset PhaseDiagram
open Five.Angular (Flow atom Z F mass)

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] {u v : E → V} {J t : E → ℝ}

open Moderate.Exchange (tableGain)

theorem slope_le_mean (u v : E → V) (hJ : ∀ e, 0 ≤ J e) (t : E → ℝ) (k : E) :
    slope u v J t k ≤ mean u v J t k := sub_le_self _ (mean_nonneg u v hJ 0 k)

theorem slope_add_le (u v : E → V) (hJ : ∀ e, 0 ≤ J e) (t : E → ℝ) (k : E) :
    mean u v J t k ≤ slope u v J t k + J k := by
  rw [slope]
  linarith only [mean_zero_le u v hJ k]

variable [DecidableEq E]

theorem deriv_F_single (u v : E → V) (hJ : ∀ e, 0 ≤ J e) (t : E → ℝ) (k : E) (x : ℝ) :
    HasDerivAt (fun z => F u v (scale J (Pi.single k 1) z) t 1)
      (mean u v (scale J (Pi.single k 1) x) t k) x := by
  refine (deriv_F u v hJ t (Pi.single k 1) x).congr_deriv ?_
  rw [sum_eq_single_of_mem k (mem_univ _), Pi.single_eq_same, mul_one]
  exact fun _ _ h => by rw [Pi.single_eq_of_ne h, mul_zero]

theorem deriv_gain_single (u v : E → V) (hJ : ∀ e, 0 ≤ J e) (t : E → ℝ) (k : E) (x : ℝ) :
    HasDerivAt (fun z => tableGain u v (scale J (Pi.single k 1) z) t 1)
      (slope u v (scale J (Pi.single k 1) x) t k) x := by
  refine (deriv_gain u v hJ t (Pi.single k 1) x).congr_deriv ?_
  rw [sum_eq_single_of_mem k (mem_univ _), Pi.single_eq_same, mul_one]
  exact fun _ _ h => by rw [Pi.single_eq_of_ne h, mul_zero]

theorem deriv_gain_zero (u v : E → V) (hJ : ∀ e, 0 ≤ J e) (t : E → ℝ) (k : E) :
    HasDerivAt (fun z => tableGain u v (scale J (Pi.single k 1) z) t 1)
      (slope u v J t k) 0 := by
  simpa only [scale_zero] using deriv_gain_single u v hJ t k 0

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Arrow
end
