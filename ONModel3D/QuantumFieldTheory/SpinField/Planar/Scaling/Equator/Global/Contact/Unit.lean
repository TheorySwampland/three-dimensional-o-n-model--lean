module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Shoulder
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Small
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Scale.Power
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The straight wing at every radius in the physical free state.
The short-wing modulus is uniform in the length of the opposite wing. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact

open Set MeasureTheory Filter
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Arm.Slot
open Rim.Move (Pull)

open StatisticalMechanics
open NonGaussian (betaChi)
open Window.Pulse

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {α : ℝ}

theorem shoulder (hν : IsFreeBoundaryState betaChi ν) (hα : 0 < α) (ha : α < 1/32) :
    Shoulder.Estimate (Plane.entropy ν) .curved α := by
  have h := Shoulder.bound hν (show 0 < 32*α by positivity) (by linarith only [ha])
  rwa [show 32*α/32 = α by ring] at h

theorem short (hν : IsFreeBoundaryState betaChi ν) (hα : 0 < α) (ha : α < 1/32) :
    ∃ δ K : ℝ, 0 < δ ∧ δ ≤ 1 ∧ 0 ≤ K ∧ Short (Plane.entropy ν) α δ K :=
  short_of (Plane.strip hν) (Plane.box hν).exterior (Plane.reflection hν) hα
    (shoulder hν hα ha)

theorem small (hν : IsFreeBoundaryState betaChi ν) (hα : 0 < α) (ha : α < 1/32) :
    Small (Plane.entropy ν) α :=
  small_of (Plane.strip hν) (Plane.box hν).exterior (Plane.reflection hν) hα
    (shoulder hν hα ha)

theorem unit (hν : IsFreeBoundaryState betaChi ν) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℝ, Tube.arm (Plane.entropy ν) 1 t ≤ K :=
  (small hν (show (0:ℝ) < 1/64 by norm_num) (by norm_num)).unit (Plane.strip hν)

theorem power (hν : IsFreeBoundaryState betaChi ν) (hα : 0 < α) (ha : α < 1/32) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {t v : ℝ}, 0 ≤ v → v ≤ 1 →
      Tube.arm (Plane.entropy ν) v t ≤ K*v^α := by
  obtain ⟨β,h₁,h₂⟩ := exists_between ha
  exact (small hν (hα.trans h₁) h₂).power (Plane.strip hν) hα h₁

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact
end
