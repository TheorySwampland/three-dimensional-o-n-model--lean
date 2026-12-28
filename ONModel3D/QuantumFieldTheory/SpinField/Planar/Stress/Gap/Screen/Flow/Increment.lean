module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Flow.Both
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Flow.Test

/-!
# The exact finite-box increment needed by the reflection estimate
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Flow

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

open StatisticalMechanics PhaseDiagram
open scoped InnerProductSpace

variable {Λ Ω : Finset Site} {S : Finset LatticeBond} {d : LatticeBond → ℝ} {C : ℝ}


def pinnedCost (Λ : Finset Site) (S : Finset LatticeBond) (d : LatticeBond → ℝ) : ℝ :=
  curvature (XY.bondCharge Λ) (fun _ => betaChi) (XY.cut S d Λ)

def freeCost (Λ : Finset Site) (S : Finset LatticeBond) (d : LatticeBond → ℝ) : ℝ :=
  curvature (XY.bondCharge Λ) (XY.freeCoupling betaChi Λ Λ) (XY.cut S d Λ)

theorem pin_of_cost (h : pinnedCost Λ S d ≤ C) : Pin Λ S d C :=
  energy_of_curvature (fun _ => Threshold.betaChi_pos.le) h

theorem deficit_of_increment (hi : ∀ e ∈ S, e.1 ∈ Λ ∧ target e ∈ Λ)
    (hc : pinnedCost Λ S d - freeCost Λ S d < C) : Deficit Λ S d C := by
  have hf (t : ℝ) : freeRatio Λ S d t =
      phi (XY.bondCharge Λ) (XY.freeCoupling betaChi Λ Λ) (XY.cut S d Λ) t :=
    freeRatio_eq (Finset.Subset.refl Λ) hi d t
  have ha (t : ℝ) : alignedRatio Λ S d t =
      phi (XY.bondCharge Λ) (fun _ => betaChi) (XY.cut S d Λ) t := rfl
  unfold pinnedCost freeCost at hc
  filter_upwards [(difference_of_curvature hc).filter_mono nhdsWithin_le_nhds] with t ht
  rw [hf, hf, phi_neg, ha]
  linarith only [ht]

def Increment : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ r : ℕ in atTop, ∀ i : Fin 3,
    pinnedCost (box (6*r-1)) (bonds r i) (direction r i) -
      freeCost (box (6*r-1)) (bonds r i) (direction r i) ≤ C

theorem Increment.gap (h : Increment) : UniformGap := by
  obtain ⟨C, hc, h⟩ := h
  refine ⟨C+1, by positivity, ?_⟩
  filter_upwards [h, eventually_gt_atTop 0] with r hr hp i
  exact deficit_of_increment (endpoints hp i) ((hr i).trans_lt (lt_add_one _))

theorem Increment.both {ν : ProbabilityMeasure (SpinConfiguration 2)}
    (h : Increment) (hν : IsFreeBoundaryState betaChi ν) : Both ν :=
  h.gap.both hν


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Flow
end
