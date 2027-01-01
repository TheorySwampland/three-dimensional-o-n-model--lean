module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Radial.System
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Leg.Sample
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Dyadic
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Orbit.Visit
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Mesh
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Dilation
import Mathlib.Tactic.Linarith

/-! Select the dyadic tail of the one scale-invariant cluster. This step uses no assertion about the other cluster laws. -/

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


open Equator Equator.Orbit

include d in
theorem dyadic (hS : IsRawField S) (hν : IsFreeBoundaryState betaChi ν)
    (hf : f ≠ 0) (hQ : Q ∈ clusterLaws ν S f) :
    ∃ v : ℕ → ℕ, Tendsto v atTop atTop ∧
      HasFieldLimit atTop (fun i => law ν S (probeUnit ν S f) (Harmonic.Magnetic.mesh (v i))) Q := by
  obtain ⟨t,ht,hY⟩ := ((probe_trajectory hν hS hf).mem Q).mp hQ
  have hl := Real.log_pos (one_lt_two : (1:ℝ) < 2)
  obtain ⟨v,hv,hw⟩ := Selection.Speed.exists_preceding 0 hl ht
  refine ⟨v,hv,Selection.probe_limit_of_tendsto hν hS hf (Harmonic.Magnetic.vanishing hv) ?_⟩
  intro V hV
  let Y := law ν S (probeUnit ν S f)
  have hU : Y ⁻¹' V ∈ atBot ⊓ comap Y (𝓝 Q) := mem_inf_of_right (preimage_mem_comap hV)
  have hu := fixed_window hν hS hf ht hY (Selection.Meet.Restart.scales d.covariance) hU (Real.log 2) zero_lt_one
  apply mem_map.mpr
  filter_upwards [hw,hu] with i hi hi'
  have hd' : |Selection.Speed.time 0 (Real.log 2) (v i) - t i| ≤ Real.log 2 :=
    abs_le.mpr ⟨by linarith only [hi.2], by linarith only [hi.1,hl]⟩
  have hhit := (hi' _ hd').1
  rw [add_sub_cancel] at hhit
  change Y (Harmonic.Magnetic.mesh (v i)) ∈ V
  rw [← Equator.Global.dyadic]
  exact hhit

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Single
end
