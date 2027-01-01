module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Single.Sample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Endpoint
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Spectrum
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Standard
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Realization
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Dilation
import Mathlib.Tactic.Linarith

/-! The vacuum and magnetic layers are exhausted at the selected cluster law. The argument does not assume that all cluster laws are scale invariant. -/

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


open Selection.Letter.Packet.Field.Annulus.Symmetry
open Selection.Network.Flow (Spectrum)
open Equator.Rigid (Growth normalized_regular)

include d in
theorem spectrum (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) (hQ : Q ∈ clusterLaws ν S f) : Spectrum Q Δ := by
  obtain ⟨_,hg⟩ := Growth.of_twist hν Current.bounded_twist
  obtain ⟨hl,hu,hc,_⟩ := hg.calibrated hν hS hf hQ (Selection.Meet.Restart.scales d.covariance)
  have hΔ : 0 < Δ := by linarith only [hl,hg.gap]
  have he : Δ ≤ 3/4 := by linarith only [hu,hg.gap]
  have ho := (normalized_regular hν hS hf hQ hc).2.1
  obtain ⟨ha⟩ := Physical.sample hν hS hf hQ d
  have hm := full d hν hS hf hQ hΔ he
  exact ⟨d,ho,hΔ,he.trans_lt (by norm_num),Selection.Network.Flow.Spectrum.zero d ho ha hm hΔ,
    Selection.Network.Flow.Spectrum.magnetic d ho ha hm hΔ⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Single
end
