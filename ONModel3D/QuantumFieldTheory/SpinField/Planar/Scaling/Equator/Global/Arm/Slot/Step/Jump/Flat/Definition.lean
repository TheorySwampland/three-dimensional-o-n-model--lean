module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Frame
import Mathlib.Tactic.Linarith

/-! # Straight tests with a fixed horizontal buffer

The graph field of a frame is ignored here. The middle band has
half length R and the two buffers reach a distance R / 5 beyond
each end. Both conventions use the same strict lower half space. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step

open MeasureTheory Set Filter
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep

variable {S : Finset Sweep.Site → ℝ} {b r v w l ε : ℝ} {z : ℂ}

open Buffer

namespace Frame

variable (F : Frame)

def flatZone := {z | |F.x z| < 6*F.R/5 ∧ |F.y z| < 4*F.R}

def flatBand := F.flatZone ∩ {z | |F.x z| < F.R ∧ |F.y z| < F.e}

def flatLower := (F.flatZone ∩ {z | F.y z < 0}) \ F.flatBand

def flatUpper := (F.flatZone ∩ {z | 0 ≤ F.y z}) \ F.flatBand

def flatReading (S : Finset Sweep.Site → ℝ) := price S F.flatBand F.flatLower F.flatUpper

theorem window_flatZone : Sweep.Window F.flatZone := by
  refine ⟨((isOpen_lt F.continuous_x.abs continuous_const).inter
    (isOpen_lt F.continuous_y.abs continuous_const)).measurableSet,?_⟩
  refine F.window_zone.bounded.subset ?_
  intro z hz
  obtain ⟨hx,hy⟩ := hz
  exact ⟨by linarith only [hx,abs_nonneg (F.x z)],
    by linarith only [hy,abs_nonneg (F.y z)]⟩

theorem window_flatBand : Sweep.Window F.flatBand :=
  ⟨F.window_flatZone.measurable.inter ((isOpen_lt F.continuous_x.abs continuous_const).inter
    (isOpen_lt F.continuous_y.abs continuous_const)).measurableSet,
    F.window_flatZone.bounded.subset inter_subset_left⟩

theorem window_flatLower : Sweep.Window F.flatLower :=
  Sweep.Window.sdiff ⟨F.window_flatZone.measurable.inter
    (isOpen_lt F.continuous_y continuous_const).measurableSet,
    F.window_flatZone.bounded.subset inter_subset_left⟩ F.window_flatBand

theorem window_flatUpper : Sweep.Window F.flatUpper :=
  Sweep.Window.sdiff ⟨F.window_flatZone.measurable.inter
    (isClosed_le continuous_const F.continuous_y).measurableSet,
    F.window_flatZone.bounded.subset inter_subset_left⟩ F.window_flatBand

end Frame

namespace Jump.Flat

def Bound (S : Finset Sweep.Site → ℝ) (C D : ℝ) : Prop :=
  ∀ F : Frame, 0 < F.R → 0 < F.e → F.e ≤ 5*F.R/2 → D ≤ F.R →
    F.flatReading S ≤ C * (F.e / F.R)

end Jump.Flat

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step
end
