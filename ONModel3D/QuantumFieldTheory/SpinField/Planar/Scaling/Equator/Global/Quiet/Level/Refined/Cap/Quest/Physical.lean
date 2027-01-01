module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Quest.Reality
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Motion.Physics.Actual

/-! The modular conjugation of every centered physical disk sends
each compact scalar generator into the same sector. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Quest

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

open Cap.Scalar (generators generated)

include hp in
theorem physical (K : Kinematics G) (hD : DiskLaw G) (hY : Rays G)
    {c : ℝ} (d : Scalar.Law Q c Δ)
    (hs : 0 < s) (u : Cyclic (planeNet (G).net (Metric.ball 0 s)) (G).vacuum)
    (v : Cyclic (planeNet (G).net (Metric.ball 0 s)).commutant (G).vacuum) :
    ∀ z ∈ generators J c, polar (standard u v) z ∈ generated (generators J c) := by
  rintro _ ⟨a,rfl⟩
  have hg := Trace.actual_grid hν hS ha hl hn hu hv ht he
  have hi : planeNet (G).net (Metric.ball 0 s) = Disk.double G s := by
    have hN {A : Set ℂ} (ho : IsOpen A) : planeNet (G).net A =
        Light.Plane.localNet hν (nested_le U hv) (ht.mono_left hu) A := hg.plane ho
    rw [hN Metric.isOpen_ball,Corner.double_disk]
    exact disc_disk hν hS ha hl hn hu hv ht he s
  have heq {A B : VonNeumannAlgebra (Hilbert hν (nested_le U hv) (ht.mono_left hu))}
      (h : A = B) (u : Cyclic A (G).vacuum) (v : Cyclic A.commutant (G).vacuum)
      (z : StandardAt B (G).vacuum) : standard u v = standard z.1 z.2 := by
    subst B
    rfl
  rw [heq hi u v (Disk.double_standard G hs)]
  have hh := Disk.physical_radius r hν hS ha hl hn hu hv ht he hp d.scales d.conformal K hD hY hs a.wave
  rw [Disk.Path.j_star,real_wave] at hh
  obtain ⟨b,hb⟩ := inverted d hs a
  exact Scalar.basic ⟨b,(congrArg J hb).trans hh.symm⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Quest
