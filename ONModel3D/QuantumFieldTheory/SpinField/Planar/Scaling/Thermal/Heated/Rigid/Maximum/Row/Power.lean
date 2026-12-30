module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Maximum.Row.Sequence

/-! A diverging width ratio makes every fixed observation fraction available at the primary maximum. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Maximum.Run

open Critical Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress
open Stress.Fixed (Observable IsBoundedObservable)
open Detect (Row)
open NonGaussian (betaChi)
open NonGaussian.Bridge.Arm (readCharge)
open Length.Weak (level level_pos level_sq)
open Heat (cosine)
open Truncate (Strong high high_nonneg)
open Truncate.IR (response shiftedRead)
open scoped Topology

variable {β C B N D δ ε : ℝ} {μ : Collision.State} {a b x y z : Site}
    {R r T n J k : ℕ} {l : Observable → ℝ}

open Rigid.Local (Flip)
open Rigid.Local.Flip (act zero zero_act)
variable {ν : Collision.State} {L : ℕ}

open Truncate.IR (Regularity response_shift)

variable (s : Run ν)

theorem regularity (hr : Tendsto s.ratio atTop atTop) :
    Regularity s.R s.seq.β s.seq.l := by
  refine ⟨?_,(2:ℝ)^(95/32:ℝ),by positivity,?_⟩
  · intro k _
    filter_upwards [s.late.eventually_ge_atTop k] with i hi
    exact (s.d i).reader (Nat.mul_le_mul_right _ hi)
  intro k _ δ hδ
  filter_upwards [s.late.eventually_ge_atTop k,hr.eventually_ge_atTop δ⁻¹] with i hi hh z hz r hl hu
  let d := s.d i
  have hs : δ⁻¹ ≤ (d.R:ℝ) / s.n i := hh
  rw [le_div_iff₀ (Nat.cast_pos.mpr d.pos),inv_mul_le_iff₀ hδ] at hs
  have hn : s.n i ≤ r := Nat.cast_le.mp (hs.trans hl)
  have hk : k*s.R i ≤ s.J i*d.R := Nat.mul_le_mul_right _ hi
  have hp := d.peak.price z (Cut.box_subset hk hz) r hn (hu.trans hk)
  have ht := scaled d.peak.positive hp
  rw [Real.mul_rpow zero_le_two (by positivity)] at ht
  change Strong _ 128 (shiftedRead (response (state ν (s.n i)) d.a d.b d.N) z) r _
  rw [response_shift d.peak.row]
  exact ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Maximum.Run
