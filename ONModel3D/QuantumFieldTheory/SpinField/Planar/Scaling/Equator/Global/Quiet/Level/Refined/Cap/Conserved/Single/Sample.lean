module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Single.Control
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Mode.Formula
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Magnetic.Kernel
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! All distinct moving magnetic words have the same normalization on this tail. Their Cartesian odd channel is therefore the full single-leg channel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Single

open Critical Collision Filter MeasureTheory QFTInfra.Foundation NonGaussian
open Collision.Ring (Gauge BoxBound factor factor_pos spinUnit link reach mem_box_reach_iff)
open Harmonic.Magnetic (mesh vanishing)
open Harmonic.Spatial (point unit unit_pos unit_zero)
open Thermal.Bond (price)
open Equator.Rigid (normalizedKernel normalizedLaw)
open Selection.Letter.Packet.Field.Radial (System)
open Uniqueness.Rank.Radial.Wall.Read (gain)
open scoped Topology

variable {ν : Collision.State} {S : LatticeFamily} {f : RealTest} {Q : FieldLaw 2}
    {Δ r ε : ℝ} {u : ℕ → ℕ} {a : ℕ → Spacing} {x y : Point 2}
variable (d : System Q Δ)


theorem sample (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) (hQ : Q ∈ clusterLaws ν S f) (hlo : 0 < Δ) (hhi : Δ ≤ 3/4) :
    ∃ u, Thermal.Dose.Leg.Sample ν (adjust (chargeUnit d) (probeUnit ν S f))
      (normalizedKernel Q) Δ (Real.sqrt 2)⁻¹ u := by
  obtain ⟨u,hu,hl⟩ := dyadic d hS hν hf hQ
  refine ⟨u,hu,charge_control d hS hlo hhi hν hf hu hl.1,by positivity,?_⟩
  intro v hv n l x hx y hy
  have ht : Tendsto (fun k => law ν S (probeUnit ν S f) (mesh k)) (map u atTop) (𝓝 Q) :=
    tendsto_map'_iff.mpr hl.1
  have hw : Tendsto v atTop atTop := hv.mono_right hu
  have hp := Equator.Magnetic.tendsto hν hS hf (vanishing hw) (ht.comp hv) l hx (x := y) hy
  have he : normalizedKernel Q n l x = gain Q ^ n * Equator.Magnetic.kernel Q n l x := rfl
  rw [he,← mul_assoc]
  refine (hp.const_mul (((Real.sqrt 2)⁻¹)^n * gain Q ^ n)).congr fun i => ?_
  simp only [Function.comp_apply,spinUnit,adjust,chargeUnit,div_eq_mul_inv,mul_pow]
  ring

include d in
theorem full (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) (hQ : Q ∈ clusterLaws ν S f) (hlo : 0 < Δ) (hhi : Δ ≤ 3/4) :
    Stress.Fusion.Odd.Full (normalizedKernel Q) Δ := by
  obtain ⟨_,h⟩ := sample d hν hS hf hQ hlo hhi
  exact h.full (Stress.Fixed.Gap.Screen.Mode.magnetic_conformal d.geometry.conformal)
    d.geometry.continuous hlo

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Single
end
