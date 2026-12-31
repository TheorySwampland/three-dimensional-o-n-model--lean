module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Boost.Physical.Action
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Boost.Source.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Boost.Phase.Actual
public import Mathlib.Tactic.Linarith

/-! Apply the radial construction at each cutoff on the fixed physical grid, then remove the cutoff in the source representation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Boost.Physical


open Critical Critical.Interaction Filter MeasureTheory NonGaussian Set
open Critical.Rotation (Plane)
open Equator.Loop.Time
open Planar.Recovery.Plane (Realization)
open Planar.Recovery.Plane.Embedding (j j_vacuum)
open Light.Plane (nested_le rectangle localNet localNet_mono)
open Rigid.Special.Axis.Trace (actual_grid)
open Rigid.Special.Axis.Transfer (planeComplex)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Modular.Inclusion (Kinematics)
open scoped Topology ContDiff

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {t : ℕ → ℝ} {U : Ultrafilter ℕ} {V : Ultrafilter (ℕ × ℕ)}
    {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {Q : FieldLaw 2} {π : ℕ → Ξ → SpinConfiguration 2} {G : Ξ → Field 2}
    {S : LatticeFamily} {p : RealTest} {a : ℕ → Spacing}
    (r : Realization ρ ν.toMeasure Q π G (fun n => Recovery.Strong.Mesh.field S (probeUnit ν S p) (a n)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (hl : Tendsto (fun n => law ν S (probeUnit ν S p) (a n)) atTop (𝓝 Q))
    (hn : Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    (hu : (U : Filter ℕ) ≤ atTop) (hv : (V : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    (ht : Tendsto t atTop atTop) (he : ∀ n, (a n).val = (Real.exp (t n))⁻¹)

local notation "j₀" => j r hν hS ha hl hn hu (nested_le U hv) ht he
local notation "htU" => ht.mono_left hu
local notation "P₀" => Planar.Recovery.Plane.Physical.ground hν hS ha hl hn hu hv ht he

open UniqueCFT.Modular (Cyclic)
open UniqueCFT.Geometry.Wedge (Motion)
open Metric

set_option maxHeartbeats 1600000 in
theorem planes (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p)
    {Δ c : ℝ} {m : MomentFamily 2} (hc : Stress.ConformalLaw Q Δ) (K : Kinematics P₀)
    (hm : RepresentsMoments Q m) (hunit : Stress.UnitCovariance (Q.map fun w => c • w) Δ)
    (hΔ : Δ ∈ Ioo (0:ℝ) 1) (hreg : FirstZero.RegularLaw (Q.map fun w => c • w))
    (T : ℝ) (hT : 0 ≤ T) (hs : Δ ∈ Ioo (0:ℝ) (3/2))
    (hcy : Cyclic (planeNet (P₀).net (ball 0 2)) (j₀ (Sphere.state hunit hreg hs T))) :
    Planes P₀ (j₀ (Sphere.state hunit hreg hs T)) := by
  let ht' := tilt_preserving hν hS hp hQ
  let a₀ : ∀ n, Radial.Datum hunit ht' hm n :=
    fun n => Classical.choice (Radial.exists_datum hunit hν hS hp hQ hm hΔ n)
  let y (n : ℕ) := Phase.compact hreg hΔ (a₀ n) T
  have hrot (θ : ℝ) (n : ℕ) : (turn_keeps hν hS hp hQ θ).act (y n) = y n :=
    turn _ hΔ (a₀ n).density (((a₀ n).total hunit hreg hΔ T).exp_mem rate_pos (Radial.scale_pos Δ T))
  have hsep (n : ℕ) : Fold.Separates P₀ (j₀ (y n)) :=
    Source.physical r hν hS ha hl hn hu hv ht he hp hQ hc K hm hunit hΔ hreg
      (Radial.smooth _ _) (Radial.support _ _) (Radial.upper _ _) zero_le_one (a₀ n).density hT
      (((a₀ n).total hunit hreg hΔ T).exp_mem rate_pos (Radial.scale_pos Δ T))
  obtain ⟨J,hb,hg⟩ := actions r hν hS ha hl hn hu hv ht he hp hQ K y hrot hsep
  have hact (n i) : RayAction ((P₀).net.cut 0) j₀ ((a₀ n).sample i) :=
    RayReading.action r hν hS ha hl hn hu hv ht he hp hQ K ((a₀ n).reads i)
      (((Radial.upper (3-Δ) n).window i).flatTest_inside _
        ⟨(half_pos Real.pi_pos).le,half_le_self Real.pi_pos.le⟩)
  obtain ⟨-,hx⟩ := Standard.normalized hunit hreg hs hν hS ha hl hn j₀ T
  rw [← hx] at hcy ⊢
  obtain ⟨e⟩ := Phase.exhaust hreg hΔ a₀
    (Phase.actual r hν hS ha hl hn hu hv ht he hp hQ hm hunit)
    (angleReach r hν hS ha hl hn hu hv ht he hp hQ) hact (Standard.whole hunit hreg hs T) hcy
  exact Phase.normalize (e.planes K (j := J) hb hg)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Boost.Physical
end
