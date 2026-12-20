module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Disc
public import Mathlib.Analysis.Convex.Function

/-! Finite torus weights tilted independently at each site in the shared
transverse projection. The normalization keeps the observable explicit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge

open MeasureTheory StatisticalMechanics.PhaseDiagram
open scoped InnerProductSpace

variable {N : ℕ+} {T : Type}

structure IsChargeWeight (i j : Fin N) (g : T → Transverse i j → ℝ) : Prop where
  continuousOn : ∀ t, ContinuousOn (g t) (Metric.closedBall 0 1)
  positive : ∀ t, ∀ u ∈ Metric.closedBall (0 : Transverse i j) 1, 0 < g t u
  concave : ∀ t, ConcaveOn ℝ (Metric.closedBall (0 : Transverse i j) 1)
    (fun u => Real.log (g t u))

variable [AddCommGroup T] [Fintype T]

def chargeWeight (β : ℝ) (π : Site →+ T) (i j : Fin N) (g : T → Transverse i j → ℝ)
    (η : T → Spin N) : ℝ :=
  torusWeight β π η * ∏ t, g t (spinProj i j (η t)).val

def chargePartition (β : ℝ) (π : Site →+ T) (i j : Fin N) (g : T → Transverse i j → ℝ) : ℝ :=
  ∫ η, chargeWeight β π i j g η ∂spinProduct N T

def chargeMean (β : ℝ) (π : Site →+ T) (i j : Fin N) (g : T → Transverse i j → ℝ)
    (F : (T → Spin N) → ℝ) : ℝ :=
  (∫ η, F η * chargeWeight β π i j g η ∂spinProduct N T) / chargePartition β π i j g

variable {i j : Fin N} {g : T → Transverse i j → ℝ}

theorem IsChargeWeight.continuous_weight (hg : IsChargeWeight i j g) (β : ℝ) (π : Site →+ T) :
    Continuous (chargeWeight β π i j g) := by
  refine (continuous_torusWeight _ _ _).mul (continuous_finsetProd _ fun t _ => ?_)
  exact (hg.continuousOn t).comp_continuous
    (continuous_subtypeVal.comp ((continuous_spinProj i j).comp (continuous_apply t)))
    (fun η => (spinProj i j (η t)).property)

theorem IsChargeWeight.weight_pos (hg : IsChargeWeight i j g) (β : ℝ) (π : Site →+ T)
    (η : T → Spin N) : 0 < chargeWeight β π i j g η :=
  mul_pos (Real.exp_pos _) (Finset.prod_pos fun t _ => hg.positive _ _ (spinProj i j (η t)).property)

theorem IsChargeWeight.partition_pos (hg : IsChargeWeight i j g) (β : ℝ) (π : Site →+ T) :
    0 < chargePartition β π i j g := by
  rw [chargePartition,integral_pos_iff_support_of_nonneg (fun η => (hg.weight_pos β π η).le)
    ((hg.continuous_weight _ _).integrable_of_hasCompactSupport (.of_compactSpace _)),
    Function.support_eq_univ (fun η => (hg.weight_pos β π η).ne'),measure_univ]
  exact one_pos

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge
end
