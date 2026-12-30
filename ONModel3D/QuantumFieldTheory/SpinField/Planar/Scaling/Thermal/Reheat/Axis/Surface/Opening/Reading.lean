module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Face
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Support
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Hole.Dense
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Hole.Pull
import Mathlib.Tactic.Positivity

/-! Every real contraction in the zero record admits finite digit
readings of norm at most one on the thermal rows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening

open Critical Filter MeasureTheory StatisticalMechanics.PhaseDiagram
open Equator.Plane.Bridge (Config)
open Length (Band)
open Recovery.Plane.Transport
open Recovery.Plane (face face_le)
open Recovery.Plane.Contact (realizable bounded_realization)
open Recovery.Separation.Transfer (Square)
open Recovery.Plane.Hole (Reading)
open Recovery.Plane.Hole.Pull (pull pull_ae distance_sq measurable_value)
open Selection.Letter.Packet.Field.Plane (zeroRecord)
open scoped Topology

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {b : ℕ → Band} {μ : FieldLaw 2} {π : ℕ → Ξ → Config} {G : Ξ → Field 2}
    {S : LatticeFamily} {a z : ℕ → Spacing}
    (r : Realization ρ b μ π G (fun i => Recovery.Strong.Mesh.field S (fun _ => z i) (a i)))
    (hS : IsRawField S) (h : Reheat.Realization S b a z μ)

include hS h

theorem face_limit {x : Lp ℝ 2 μ.toMeasure} (hx : x ∈ lpMeas ℝ ℝ zeroRecord 2 μ.toMeasure) :
    Tendsto (fun n => (record ρ (pulled_le (r.mesh n) face_le)).starProjection (embed r.field x))
      atTop (𝓝 (embed r.field x)) :=
  realizable.mp (plane_recovered r hS (Surface.Plane.Arm.supported hS ⟨b, a, z, h⟩ hx))

include r in
theorem reading (x : Lp ℝ 2 μ.toMeasure) (hx : x ∈ lpMeas ℝ ℝ zeroRecord 2 μ.toMeasure)
    (hb : ∀ᵐ ω ∂μ.toMeasure, |x ω| ≤ 1) :
    ∃ d : ℕ → Reading, Square ρ (fun n ξ => (d n).value (π n ξ)) (⇑x ∘ G) := by
  have hb' : ∀ᵐ ξ ∂ρ, |embed r.field x ξ| ≤ 1 := by
    filter_upwards [Lp.coeFn_compMeasurePreserving x r.field, r.field.quasiMeasurePreserving.ae hb]
      with ξ he hi
    rw [show embed r.field x ξ = _ from he]
    exact hi
  choose W hw hW he using fun n => bounded_realization (r.mesh n) face_le zero_le_one hb'
  choose d hd using fun n => Recovery.Plane.Hole.Dense.approximate (XY.freeState (b n))
    (ε := 1 / ((n:ℝ) + 1)) (by positivity) (hw n) (hW n)
  refine ⟨d, (tendsto_iff (fun n => pull_ae (r.mesh n) (d n))
    (Lp.coeFn_compMeasurePreserving x r.field)).mp ?_⟩
  apply tendsto_of_tendsto_of_dist (face_limit r hS h hx)
  refine squeeze_zero (fun _ => dist_nonneg) (fun i => ?_)
    (show Tendsto (fun i : ℕ => Real.sqrt (1 / ((i:ℝ) + 1))) atTop (𝓝 0) by
      simpa only [Real.sqrt_zero] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).sqrt)
  rw [← Real.sqrt_sq dist_nonneg, dist_comm, distance_sq (pull_ae (r.mesh i) (d i)) (he i)]
  apply Real.sqrt_le_sqrt
  have hm : Measurable (fun σ => ((d i).value σ - W i σ) ^ 2) :=
    ((measurable_value _).sub ((hw i).mono face_le le_rfl)).pow_const 2
  refine le_trans (le_of_eq ?_) (hd i)
  rw [← (r.mesh i).map_eq]
  exact (integral_map (r.mesh i).aemeasurable hm.aestronglyMeasurable).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening
end
