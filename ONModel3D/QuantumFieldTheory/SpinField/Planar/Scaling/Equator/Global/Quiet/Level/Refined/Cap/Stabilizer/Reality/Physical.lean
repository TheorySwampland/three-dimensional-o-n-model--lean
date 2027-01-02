module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Stabilizer.Reality.Wave
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Quest.Reality
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Motion.Physics.Actual

/-! Use the time reflection of the actual realization. It fixes both the compact real waves and the local net on the same plane. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Stabilizer.Reality

open Critical Critical.Interaction Filter MeasureTheory NonGaussian
open Rigid.Special.Axis
open Equator.Loop.Time
open Light.Plane (nested_le)
open Planar.Recovery.Plane (Realization space)
open Planar.Recovery.Plane.Embedding (j)
open UniqueCFT.Entropy.Pulse (planeNet)
open Rigid.Special.Axis.Dilation.Reality (plane_origin plane_net)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {t : ℕ → ℝ} {U : Ultrafilter ℕ} {V : Ultrafilter (ℕ × ℕ)}
    {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {Q : FieldLaw 2} {π : ℕ → Ξ → SpinConfiguration 2} {X : Ξ → Field 2}
    {S : LatticeFamily} {p : RealTest} {a : ℕ → Spacing}
    (r : Realization ρ ν.toMeasure Q π X
      (fun n => Planar.Recovery.Strong.Mesh.field S (probeUnit ν S p) (a n)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (hl : Tendsto (fun n => law ν S (probeUnit ν S p) (a n)) atTop (𝓝 Q))
    (hn : Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    (hu : (U : Filter ℕ) ≤ atTop) (hv : (V : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    (ht : Tendsto t atTop atTop) (he : ∀ n, (a n).val = (Real.exp (t n))⁻¹)

local notation "J₀" => j r hν hS ha hl hn hu (nested_le U hv) ht he
local notation "G₀" => Planar.Recovery.Plane.Physical.ground hν hS ha hl hn hu hv ht he

theorem physical : Real G₀ J₀ := by
  have g := Trace.actual_grid hν hS ha hl hn hu hv ht he
  refine ⟨Dilation.Reality.plane hν (nested_le U hv) (ht.mono_left hu),
    plane_origin hν (nested_le U hv) (ht.mono_left hu),fun c w => ?_,fun A ho => ?_⟩
  · rw [Disk.Path.j_star,Quest.real_wave]
  have hM : planeNet (G₀).net A = Light.Plane.localNet hν (nested_le U hv)
      (ht.mono_left hu) A := g.plane ho
  rw [hM]
  exact plane_net _ _ _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Stabilizer.Reality
end
