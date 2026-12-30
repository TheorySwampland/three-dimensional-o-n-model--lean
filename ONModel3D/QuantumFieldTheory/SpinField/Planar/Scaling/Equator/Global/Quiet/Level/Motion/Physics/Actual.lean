module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Motion.Physics.Shift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Corner.Invert.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Lift.Shift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Actual

/-! Carry the half-plane algebra to every disk about the origin
while keeping the action on every vector of the magnetic plane. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Disk

open Critical Critical.Interaction Filter MeasureTheory NonGaussian
open QFTInfra.WightmanAxiom
open Rigid.Special.Axis
open Equator.Loop.Time
open Light.Plane (nested_le Hilbert)
open Planar.Recovery.Plane (Realization space vacuum common)
open Planar.Recovery.Plane.Embedding (j)
open UniqueCFT.Modular UniqueCFT.Modular.Inclusion
open UniqueCFT.Entropy.Sector (Rays)
open UniqueCFT.Modular.Sector (DiskLaw)
open UniqueCFT.Geometry.Wedge (Motion)
open scoped Topology
open Metric
open UniqueCFT.Geometry.Pulse (plane)
open UniqueCFT.Entropy.Pulse (planeNet)
open Planar.Recovery.Plane.Cone.Physical (translation_vacuum)
open Planar.Recovery.Plane.Footprint (planeLift)
open Rigid.Special.Axis.Dilation.Reality (plane_origin plane_net)
open Thermal.Dose.Transport.Physical (disc_disk)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {t : ℕ → ℝ} {U : Ultrafilter ℕ} {V : Ultrafilter (ℕ × ℕ)}
    {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {Q : FieldLaw 2} {π : ℕ → Ξ → SpinConfiguration 2} {X : Ξ → Field 2}
    {S : LatticeFamily} {p : RealTest} {a : ℕ → Spacing} {Δ : ℝ} {s : ℝ}
    (r : Realization ρ ν.toMeasure Q π X (fun n => Planar.Recovery.Strong.Mesh.field S (probeUnit ν S p) (a n)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (hl : Tendsto (fun n => law ν S (probeUnit ν S p) (a n)) atTop (𝓝 Q))
    (hn : Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    (hu : (U : Filter ℕ) ≤ atTop) (hv : (V : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    (ht : Tendsto t atTop atTop) (he : ∀ n, (a n).val = (Real.exp (t n))⁻¹)
    (hp : p ≠ 0) (hd : Scales Q Δ) (hc : Stress.ConformalLaw Q Δ)

local notation "J" => j r hν hS ha hl hn hu (nested_le U hv) ht he
local notation "G" => Planar.Recovery.Plane.Physical.ground hν hS ha hl hn hu hv ht he
local notation "T" => Planar.Recovery.Plane.Cone.Physical.translation hν hv (ht.mono_left hu)
local notation "Θ" => Dilation.Reality.plane hν (nested_le U hv) (ht.mono_left hu)
local notation "h₀" => common hν hS ha hl hn

theorem translated (w : ℂ) (x : space Q) :
    (T).op (plane w) (J x) = J ((shiftKeeps hc w).act x) := by
  rw [MagneticNet.j_shift]
  refine congrArg J (Subtype.ext ?_)
  change (Planar.Recovery.Plane.planeSpace Q).starProjection ((shiftKeeps hc w).act x).val = _
  exact Submodule.starProjection_eq_self_iff.mpr ((shiftKeeps hc w).act x).property

include hc in
theorem time_shift (w : ℂ) (x : space Q) :
    (Θ).act ((T).op (plane w) (J x)) = (T).op (plane w) ((Θ).act (J x)) := by
  rw [Path.j_star,translated r hν hS ha hl hn hu hv ht he hc,Path.j_star,
    translated r hν hS ha hl hn hu hv ht he hc]
  refine congrArg J (Subtype.ext ?_)
  exact Path.pull_real (shiftKeeps hc w).preserving x.val

include hp in
theorem physical_reflections (K : Kinematics G) (hD : DiskLaw G) (hY : Rays G)
    (hi : Corner.Circles G) : Reflections hd hc h₀ G J := by
  have g := Trace.actual_grid hν hS ha hl hn hu hv ht he
  have hN {A : Set ℂ} (ho : IsOpen A) : planeNet (G).net A =
      Light.Plane.localNet hν (nested_le U hv) (ht.mono_left hu) A := g.plane ho
  refine reflections_of_circles hd hc h₀ Θ (plane_origin hν (nested_le U hv) (ht.mono_left hu))
    (fun A ho => ?_) g.covariant (translation_vacuum hν hv (ht.mono_left hu))
    (translated r hν hS ha hl hn hu hv ht he hc)
    (time_shift r hν hS ha hl hn hu hv ht he hc) (fun s => ?_)
    (fun {s} hs => physical_radius r hν hS ha hl hn hu hv ht he hp hd hc K hD hY hs) hi
  · rw [hN ho]
    exact plane_net _ _ _ _
  · rw [hN isOpen_ball,Corner.double_disk]
    exact disc_disk hν hS ha hl hn hu hv ht he s

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Disk
