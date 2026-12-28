module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Pole
import Mathlib.Tactic.Linarith

/-! # A rectangular test on a measurable graph

Coordinates are centered at the rectangle midpoint. The two
buffers fill the rectangle below and above the graph after removal
of the central band. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step

open MeasureTheory Set Filter
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep

variable {S : Finset Sweep.Site → ℝ} {b r v w l ε : ℝ} {z : ℂ}

open Buffer

structure Frame where
  d : Side
  p : Pole
  a : ℝ
  b : ℝ
  R : ℝ
  e : ℝ
  graph : ℝ → ℝ

namespace Frame

variable (F : Frame)

def x (z : ℂ) := along F.d z - F.a

def y (z : ℂ) := rise F.p z - F.b

def zone := {z | |F.x z| < 2*F.R ∧ |F.y z| < 8*F.R}

def band := F.zone ∩ {z | |F.x z| < F.R ∧ |F.y z - F.graph (F.x z)| < F.e}

def lower := (F.zone ∩ {z | F.y z < F.graph (F.x z)}) \ F.band

def upper := (F.zone ∩ {z | F.graph (F.x z) ≤ F.y z}) \ F.band

def reading (S : Finset Sweep.Site → ℝ) := price S F.band F.lower F.upper

theorem continuous_x : Continuous F.x := (along_continuous _).sub continuous_const

theorem continuous_y : Continuous F.y := (rise_continuous _).sub continuous_const

theorem window_zone : Sweep.Window F.zone := by
  refine ⟨((isOpen_lt F.continuous_x.abs continuous_const).inter
    (isOpen_lt F.continuous_y.abs continuous_const)).measurableSet,?_⟩
  refine isBounded_iff_forall_norm_le.mpr
    ⟨(2*F.R + |F.a|) + (8*F.R + |F.b|),?_⟩
  intro z hz
  refine (Complex.norm_le_abs_re_add_abs_im z).trans (add_le_add ?_ ?_)
  · rw [← along_abs F.d,← sub_add_cancel (along F.d z) F.a]
    exact (abs_add_le _ _).trans (add_le_add hz.1.le le_rfl)
  rw [← rise_abs F.p,← sub_add_cancel (rise F.p z) F.b]
  exact (abs_add_le _ _).trans (add_le_add hz.2.le le_rfl)

theorem window_band (h : Measurable F.graph) : Sweep.Window F.band := by
  refine ⟨F.window_zone.measurable.inter ?_,F.window_zone.bounded.subset inter_subset_left⟩
  exact (measurableSet_lt F.continuous_x.abs.measurable measurable_const).inter
    (measurableSet_lt (continuous_abs.measurable.comp
      (F.continuous_y.measurable.sub (h.comp F.continuous_x.measurable))) measurable_const)

theorem window_lower (h : Measurable F.graph) : Sweep.Window F.lower := by
  refine Sweep.Window.sdiff ⟨F.window_zone.measurable.inter ?_,
    F.window_zone.bounded.subset inter_subset_left⟩ (F.window_band h)
  exact measurableSet_lt F.continuous_y.measurable (h.comp F.continuous_x.measurable)

theorem window_upper (h : Measurable F.graph) : Sweep.Window F.upper := by
  refine Sweep.Window.sdiff ⟨F.window_zone.measurable.inter ?_,
    F.window_zone.bounded.subset inter_subset_left⟩ (F.window_band h)
  exact measurableSet_le (h.comp F.continuous_x.measurable) F.continuous_y.measurable

end Frame

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step
end
