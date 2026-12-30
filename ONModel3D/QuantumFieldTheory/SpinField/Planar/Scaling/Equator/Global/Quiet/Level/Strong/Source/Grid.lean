module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Source.Sample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Mesh.Narrow
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Lift.Actual
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Trace.Surface
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Uniform endpoint comparison on an actual physical grid. The same
sampling scale realizes every compact truncation of the source. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong

open Critical Critical.Interaction Filter MeasureTheory NonGaussian
open Equator.Loop.Time Rigid.Special.Axis
open Light.Plane (nested_le realize)
open Planar.Recovery.Plane (Realization)
open Planar.Recovery.Plane.Embedding (j)
open UniqueCFT.Entropy.Pulse (planeNet)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {t : ℕ → ℝ} {U : Ultrafilter ℕ} {V : Ultrafilter (ℕ × ℕ)}
    {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {Q : FieldLaw 2} {π : ℕ → Ξ → SpinConfiguration 2} {G : Ξ → Field 2}
    {S : LatticeFamily} {p : RealTest} {a : ℕ → Spacing}
    (r : Realization ρ ν.toMeasure Q π G (fun n => Planar.Recovery.Strong.Mesh.field S (probeUnit ν S p) (a n)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (hl : Tendsto (fun n => law ν S (probeUnit ν S p) (a n)) atTop (𝓝 Q))
    (hn : Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    (hu : (U : Filter ℕ) ≤ atTop) (hv : (V : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    (ht : Tendsto t atTop atTop) (he : ∀ n, (a n).val = (Real.exp (t n))⁻¹)

local notation "j₀" => j r hν hS ha hl hn hu (nested_le U hv) ht he
local notation "P₀" => Planar.Recovery.Plane.Physical.ground hν hS ha hl hn hu hv ht he

theorem narrow_grid (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) {Δ : ℝ} (hd : Scales Q Δ)
    (hc : Conformal (Magnetic.kernel Q) Δ)
    (hs : ∃ c : Spacing, Samples (Sphere.calibrate hν hS hp hQ hd).2.1
      (Light.Plane.realize hν (nested_le U hv) (ht.mono_left hu)) j₀
      (Collision.adjust c (probeUnit ν S p)) a) :
    Narrow P₀ (Sphere.vector r hν hS hp ha hl hd hu (nested_le U hv) ht he)
      (Sphere.freeEnergy hν hS hp hQ hd) Δ := by
  obtain ⟨c,hc'⟩ := hs
  have hΔ : Δ < 3 := by linarith only [(Sphere.calibrate hν hS hp hQ hd).1.2]
  have he' (i) : (a i).val = Real.exp (-t i) := (he i).trans (Real.exp_neg _).symm
  have hg := Trace.actual_grid hν hS ha hl hn hu hv ht he
  intro K τ hK hτ k
  have h := hc'.compact hν hS hp ha hl hd hc hΔ hu he' hK hτ.2 k
  filter_upwards [eventually_gt_atTop 0,h] with T hT hp'
  intro M b hb hb'
  have hm : 0 < M := Real.rpow_pos_of_pos hT _
  have hb₀ : 0 < b := (Real.rpow_pos_of_pos hm _).trans_le hb
  have hs' := (hp' b hb hb').spherical hν hS hp ha hl hn hQ hd hT
  refine hs'.estimates ?_ hb₀ hg.exterior (fun ho => hg.plane ho)
  exact Sphere.vector_norm ..

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong
