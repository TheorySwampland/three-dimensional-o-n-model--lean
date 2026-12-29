module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Rim.Rule
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Rim.Rate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Rim.Start
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Rim.Wide
import Mathlib.Tactic.Linarith

/-! # A thin horizontal test against the entire exterior

The old corner in each horizontal extension is read last. The resulting
bound is uniform in the physical radius with the free state fixed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rim

open Filter MeasureTheory Set
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Arm.Slot Arm.Slot.Step.Jump

open StatisticalMechanics
open NonGaussian (betaChi)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {κ α : ℝ}

theorem rule (hν : IsFreeBoundaryState betaChi ν) (hk : 1/8 ≤ κ) (hκ : κ < 1) :
    Rate.Rule (G (Plane.entropy ν)) κ :=
  rule_of (Plane.strip hν) (Plane.box hν).exterior (Plane.reflection hν)
    (fun hq hu => slit hν hq hu) hk hκ

/-- The uniform estimate including the cost of the dyadic layers. -/
theorem sharp (hν : IsFreeBoundaryState betaChi ν) (hk : 1/8 ≤ κ) (hκ : κ < 1) :
    ∃ q₀ K : ℝ, 0 < q₀ ∧ 0 ≤ K ∧ Rate.Sharp (G (Plane.entropy ν)) κ q₀ K :=
  Rate.sharp_log hk hκ (ordered (Plane.strip hν) (Plane.box hν).exterior)
    (rule hν hk hκ) (log_bound hν)

/-- At any fixed opening the price has every power below one. -/
theorem bound (hν : IsFreeBoundaryState betaChi ν) (hk : 1/8 ≤ κ) (hκ : κ < 1)
    (ha : α < 1) : Rate.Power (G (Plane.entropy ν)) κ α := by
  obtain ⟨_,_,ht,hK,h⟩ := sharp hν hk hκ
  exact h.power ht hK ha

/-- Smaller positive proportions use the same constants as the first test. -/
theorem power (hν : IsFreeBoundaryState betaChi ν) (hk : 0 < κ) (hκ : κ < 1)
    (ha : α < 1) : Rate.Power (G (Plane.entropy ν)) κ α := by
  rcases le_total (1/8) κ with h|h
  · exact bound hν h hκ ha
  exact (bound hν le_rfl (by norm_num) ha).narrow
    (ordered (Plane.strip hν) (Plane.box hν).exterior) hk h (by norm_num)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rim
end
