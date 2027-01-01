module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Quest.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Motion.Rotation.Actual

/-! In the realization of the magnetic plane, modular conjugation at the unit disk takes every real compact source to its Kelvin transform. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Stabilizer.Spatial.Time

open Critical Critical.Interaction Filter MeasureTheory NonGaussian Set
open Rigid.Special.Axis
open Equator.Loop.Time
open Light.Plane (nested_le Hilbert)
open Planar.Recovery.Plane (Realization space)
open Planar.Recovery.Plane.Embedding (j)
open Planar.Recovery.Plane.Cone.Physical (translation translation_vacuum)
open UniqueCFT.Geometry.Wedge (Motion Translation conjugate)
open UniqueCFT.Modular.Inclusion (Ground Kinematics boostAt boostAt_eq)
open UniqueCFT.Entropy.Pulse (planeNet)
open Scalar (Test)
open UniqueCFT.Modular (polar standard Cyclic)
open UniqueCFT.Modular.Sector (DiskLaw)
open UniqueCFT.Entropy.Sector (Rays)
open Metric
open Thermal.Dose.Transport.Physical (disc_disk)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {t : ℕ → ℝ} {U : Ultrafilter ℕ} {V : Ultrafilter (ℕ × ℕ)}
    {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {Q : FieldLaw 2} {π : ℕ → Ξ → SpinConfiguration 2} {X : Ξ → Field 2}
    {S : LatticeFamily} {p : RealTest} {a : ℕ → Spacing} {c Δ : ℝ}
    (r : Realization ρ ν.toMeasure Q π X
      (fun n => Planar.Recovery.Strong.Mesh.field S (probeUnit ν S p) (a n)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (hl : Tendsto (fun n => law ν S (probeUnit ν S p) (a n)) atTop (𝓝 Q))
    (hn : Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    (hu : (U : Filter ℕ) ≤ atTop) (hv : (V : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    (ht : Tendsto t atTop atTop) (he : ∀ n, (a n).val = (Real.exp (t n))⁻¹)

def Real {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (G : Ground H) (j : space Q →ₗᵢ[ℂ] H) (d : Scalar.Law Q c Δ) :=
  ∀ (u : Cyclic (planeNet G.net (ball 0 1)) G.vacuum)
    (v : Cyclic (planeNet G.net (ball 0 1)).commutant G.vacuum)
    (a : Test Q c), polar (standard u v) (j a.wave) = j (a.circle d 0 one_pos).wave

local notation "J" => j r hν hS ha hl hn hu (nested_le U hv) ht he
local notation "G" => Planar.Recovery.Plane.Physical.ground hν hS ha hl hn hu hv ht he

theorem physical (hp : p ≠ 0) (K : Kinematics G) (hD : DiskLaw G) (hY : Rays G)
    (d : Scalar.Law Q c Δ) : Time.Real G J d := by
  intro u v b
  have hg := Trace.actual_grid hν hS ha hl hn hu hv ht he
  have hi : planeNet (G).net (ball 0 1) = Disk.double G 1 := by
    have hN {A : Set ℂ} (ho : IsOpen A) : planeNet (G).net A =
        Light.Plane.localNet hν (nested_le U hv) (ht.mono_left hu) A := hg.plane ho
    rw [hN isOpen_ball,Corner.double_disk]
    exact disc_disk hν hS ha hl hn hu hv ht he 1
  have heq {A B : VonNeumannAlgebra (Hilbert hν (nested_le U hv) (ht.mono_left hu))}
      (h : A = B) (u : Cyclic A (G).vacuum) (v : Cyclic A.commutant (G).vacuum)
      (z : UniqueCFT.Modular.Inclusion.StandardAt B (G).vacuum) : standard u v = standard z.1 z.2 := by
    subst B
    rfl
  rw [heq hi u v (Disk.double_standard G one_pos)]
  have hh := Disk.physical_radius r hν hS ha hl hn hu hv ht he hp d.scales d.conformal
    K hD hY one_pos b.wave
  rw [Disk.Path.j_star,Quest.real_wave,
    Disk.Rotation.centred d.scales d.conformal d.plane,Scalar.Test.circle_wave] at hh
  exact hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Stabilizer.Spatial.Time
end
