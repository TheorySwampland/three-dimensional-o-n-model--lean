module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Leg.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Pole.Reference

/-! A short probe is restricted only by the ratio of its price
to the actual kernel. For a pure power all short probes satisfy
the same restriction. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Leg

open Filter Collision QFTInfra.Foundation
open Return (Tail)
open Collision.Ring (Gauge homogeneous)
open Pole (tip tip_norm)
open Critical.Interaction (radius)
open scoped Topology

variable {ν : State} {z : UnitFn} {S : LatticeFamily} {μ : FieldLaw 2}
    {Δ K : ℝ} {Γ : Gauge} {y : Point 2} {U : Tail}

theorem general_unit (h : Pole.Unit Δ y) : UnitAt (homogeneous Δ) y :=
  ⟨h.norm,h.kernel⟩

theorem unit_tip_at (h : SampleAt ν S z μ Γ U) : UnitAt Γ tip :=
  ⟨tip_norm,h.tip⟩

theorem UnitAt.ne_zero (h : UnitAt Γ y) : y ≠ 0 :=
  norm_pos_iff.mp (h.norm.trans_gt zero_lt_one)

private theorem UnitAt.geometric (h : UnitAt Γ y) : Pole.Unit 0 y :=
  ⟨h.norm, by simp [powerKernel]⟩

theorem UnitAt.wall (h : UnitAt Γ y) :
    ∃ w : Ring.Wall, w.gap 0 < 0 ∧ 0 < w.gap y :=
  h.geometric.wall

theorem UnitAt.admits (h : UnitAt Γ y) {H : ℝ} {d : ℕ}
    (hH : 0 < H) (hH' : H ≤ 1/2) (hd : 4 ≤ d) :
    Pole.Admits H (1/2) d [] [y] := h.geometric.admits hH hH' hd

theorem base_pos_at (Γ : Gauge) : 0 < baseAt Γ :=
  one_div_pos.mpr (mul_pos zero_lt_two (Γ.pos (by norm_num)))

theorem base_le_at (h : SampleAt ν S z μ Γ U) : baseAt Γ ≤ 1 := by
  have hp : 1 ≤ Γ.rate (1/2) := h.unit.ge.trans
    ((h.control.dom zero_lt_one).trans (h.control.anti (by norm_num) (by norm_num)))
  exact one_div_le_one_div_of_le zero_lt_one (by linarith only [hp]) |>.trans_eq (one_div_one)

theorem approach_le (Γ : Gauge) (K : ℝ) : approach Γ K ≤ 𝓝[≠] 0 :=
  inf_le_left

theorem admissible (Γ : Gauge) (K : ℝ) : ∀ᶠ v in approach Γ K, Admissible Γ K v :=
  le_principal_iff.mp inf_le_right

theorem approach_power (h : Regular ν z Δ) :
    approach (homogeneous Δ) 16 = 𝓝[≠] 0 := by
  refine inf_eq_left.mpr (le_principal_iff.mpr ?_)
  filter_upwards [self_mem_nhdsWithin] with v hv
  have hp : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hr : 0 < radius (0-v) := radius_pos (sub_ne_zero.mpr (Ne.symm hv))
  apply h.comparable hp hr
  have hu := Ring.radius_le_two_norm (0-v)
  rw [zero_sub,norm_neg] at hu
  rw [zero_sub]
  linarith only [hp,hu]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Leg
