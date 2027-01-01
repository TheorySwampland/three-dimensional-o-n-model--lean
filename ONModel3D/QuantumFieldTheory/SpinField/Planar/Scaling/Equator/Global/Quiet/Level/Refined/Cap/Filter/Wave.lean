module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Filter.Grid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Filter.Leg
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Pose.Unit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Quest.Physical

/-! A positive exterior source gives a radial vector after the
quarter turn. The heat parameter is exactly the Euclidean resize
factor of that same source. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Filtered

open Critical Critical.Interaction Filter MeasureTheory NonGaussian
open Rigid.Special.Axis
open Equator.Loop.Time
open Light.Plane (nested_le Hilbert)
open Planar.Recovery.Plane (Realization space)
open Planar.Recovery.Plane.Embedding (j)
open UniqueCFT.Modular
open UniqueCFT.Geometry.Wedge (Motion)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Entropy.Pressure (heat)
open Thermal.Dose.Transport.Physical (radial scaling inversion)
open Thermal.Dose.Transport.Physical.Mesh (Surface)
open Cap.Scalar (Test Placement)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {t : ℕ → ℝ} {U : Ultrafilter ℕ} {V : Ultrafilter (ℕ × ℕ)}
    {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {Q : FieldLaw 2} {π : ℕ → Ξ → SpinConfiguration 2} {X : Ξ → Field 2}
    {S : LatticeFamily} {p : RealTest} {a : ℕ → Spacing} {Δ c s : ℝ}
    {r : Realization ρ ν.toMeasure Q π X (fun n => Planar.Recovery.Strong.Mesh.field S (probeUnit ν S p) (a n))}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S}
    {ha : Vanishing a} {hl : Tendsto (fun n => law ν S (probeUnit ν S p) (a n)) atTop (𝓝 Q)}
    {hn : Q.toMeasure ≠ Measure.dirac (0 : Field 2)}
    {hu : (U : Filter ℕ) ≤ atTop} {hv : (V : Filter (ℕ × ℕ)) ≤ atTop.curry atTop}
    {ht : Tendsto t atTop atTop} {he : ∀ n, (a n).val = (Real.exp (t n))⁻¹}
    (f : Surface r hν hS ha hl hn hu hv ht he)
    (hp : p ≠ 0) (d : Scalar.Law Q c Δ)

local notation "J" => j r hν hS ha hl hn hu (nested_le U hv) ht he
local notation "G" => Planar.Recovery.Plane.Physical.ground hν hS ha hl hn hu hv ht he
local notation "q₀" => f.reading r hν hS ha hl hn hu hv ht he

variable {k : Keeps Q Level.Even.Sign.antipode}
    {W : Motion (Hilbert hν (nested_le U hv) (ht.mono_left hu))}

local notation "T₀" => Disk.toDisk d.scales d.conformal d.plane one_pos

include hp in
theorem physical_leg (g : Placement G J W d k) (hc : Cross.Full g.half)
    {b : Test Q c} (hb : Cayley.Far b) :
    Cross.Leg (q₀).disk.1 (q₀).disk.2 (J b.wave) (J (T₀ (Pose.turn d hb).wave)) := by
  have hk : Pose.UnitPolar G J c := Quest.physical r hν hS ha hl hn hu hv ht he hp
    f.kinematics f.disks f.rays d one_pos
  let A := planeNet (G).net (Metric.ball 0 1)
  have hg (u : Cyclic A (G).vacuum) (v : Cyclic A.commutant (G).vacuum) :
      Cross.Leg u v (J b.wave) (J (T₀ (Pose.turn d hb).wave)) :=
    (Pose.unit g hc hk u v hb).leg
  have hA : A = Light.Plane.localNet hν (nested_le U hv) (ht.mono_left hu) (Metric.ball 0 1) :=
    (Trace.actual_grid hν hS ha hl hn hu hv ht he).plane Metric.isOpen_ball
  rw [hA] at hg
  exact hg (q₀).disk.1 (q₀).disk.2

include hp in
theorem wave (hc : Conformal (Magnetic.kernel Q) Δ) (g : Placement G J W d k)
    (hf : Cross.Full g.half) {b : Test Q c} (hb : Cayley.Far b) (hs : s ∈ Set.Ioc (0:ℝ) 1) :
    radial (inversion f.speed) (scaling f.speed) (heat f.space.clock) s
      (J (T₀ (Pose.turn d hb).wave)) =
      J (T₀ (Pose.turn d (Cayley.farther d hb hs)).wave) :=
  leg f.stage q₀ hs (physical_leg f hp d g hf hb)
    (physical_leg f hp d g hf (Cayley.farther d hb hs)) (dilation f hp d hc b hs.1)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Filtered
end
