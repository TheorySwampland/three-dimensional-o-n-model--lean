module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Sample.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Return.Link
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Fusion.Transfer
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Fusion.Estimate
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Return.Retreat
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Reading

/-! With each inward return fixed, first take the magnetic lattice
limit at the centre. The plane is placed halfway between two points
at unit distance, so the lattice radii are both moved back by two
dyadic steps. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Sample

open Critical NonGaussian Threshold Filter Scaling
open Scaling.Collision Scaling.Collision.Fusion
open Scaling.FirstZero.Orbit (Cycle lawAt Snapshot unitReading)
open Harmonic.Magnetic (mesh)

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {q : Cycle}
    {η : ℝ} {E : Set ℕ} {μ : FieldLaw 2}

theorem window (hz : Calibrated ν z E) (hS : IsRawField S)
    (ρ : Slope) {C : ℝ} (hC : 1 ≤ C) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ i in (atTop : Filter ℕ), ∀ d : ℕ, 2 ≤ d →
      GoodAt ρ ν C (i+2) (i+d+2) → i+d+2 ∈ E →
      ε ≤ repeated (lawAt ν S z (i+d+2)) 2 (near d) (far d) := by
  obtain ⟨D,hD,hd⟩ := Return.retreat hz.free ρ hC
  obtain ⟨c,hc,h⟩ := twoScale_at ρ hz.free D hD
  have hp := pointDecayConstant_pos
  have hm := mass_pos
  refine ⟨c * (1 / pointDecayConstant)^2 / mass^4, by positivity, ?_⟩
  obtain ⟨N,hN⟩ := eventually_atTop.mp hz.axis
  filter_upwards [h,eventually_ge_atTop N] with i hi hn d hd' hg hu
  have ha := step_estimate hz.free (hN (i+d+2) (by omega) hu).ge
  have hb := hi (i+d) (Nat.add_le_add_left hd' i) (hd i (i+d) hg) _
    (weight_window (by positivity))
  exact window_estimate hS hc (by positivity) ha hb

theorem positive (hz : Calibrated ν z E) (hr : Length.Rich ν η E) (hq : Return.Visits E q)
    (h : Snapshot ν S z μ q.main) : 0 < unitReading μ 2 := by
  obtain ⟨ρ,C,hC,hl⟩ := hq.link hz.free hr
  obtain ⟨ε,hε,hw⟩ := window hz h.raw ρ hC
  obtain ⟨N,hN⟩ := eventually_atTop.mp hw
  have hh := h.repeat_reading 2 target_ne_zero.symm near far near_concentrates far_concentrates
  refine hε.trans_le (ge_of_tendsto (hh.mono_left q.inward.property) ?_)
  filter_upwards [hl,(eventually_ge_atTop 2).filter_mono q.inward.property] with d hd hd'
  have hs := h.tendsto [near d,near d] [far d,far d]
  refine ge_of_tendsto ((Complex.continuous_re.tendsto _).comp hs) ?_
  have he : ∀ᶠ n in (q.main.val : Filter ℕ), n ∈ E := hq.centre
  filter_upwards [hd,he,(eventually_ge_atTop (N+d+2)).filter_mono q.main.property] with n hn he hn'
  have hi : n-d = n-d-2+2 := by omega
  have hj : n = n-d-2+d+2 := by omega
  have hb : GoodAt ρ ν C (n-d-2+2) (n-d-2+d+2) := by
    rw [← hi,← hj]
    exact hn
  have hm := hN (n-d-2) (by omega) d hd' hb (hj ▸ he)
  rw [← hj] at hm
  exact hm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Sample
