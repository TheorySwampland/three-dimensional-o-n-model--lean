module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Trace.Gram
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Trace.Integral
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.SlabTrace
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.SlabTraceReal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Embedding

/-! Strong limits of Euclidean slabs give the required heat pairs on
the physical vacuum Hilbert space, for the original lattice clock. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Trace

open Critical Collision Filter MeasureTheory NonGaussian Margin
open Critical.Rotation (EnergyPoint Plane)
open NonGaussian.Harmonic.Spectrum (Law)
open Recovery.Plane
open Recovery.Plane.Embedding (j j_heat_inner)
open Equator.Loop.Time
open Turn (Event)
open scoped Topology InnerProductSpace

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {ν : State} {Q : FieldLaw 2} {M : MomentFamily 2}
    {π : ℕ → Ξ → SpinConfiguration 2} {G : Ξ → Field 2}
    {S : LatticeFamily} {z : Spacing → Spacing} {a : ℕ → Spacing}
    (r : Realization ρ ν.toMeasure Q π G (fun n => Recovery.Strong.Mesh.field S z (a n)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (hl : Tendsto (fun n => law ν S z (a n)) atTop (𝓝 Q))
    (hn : Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    {U : Ultrafilter ℕ} (hu : (U : Filter ℕ) ≤ atTop)
    {V : Ultrafilter Light.Index} (hv : (V : Filter Light.Index) ≤ Light.mesh U)
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop) (he : ∀ n, (a n).val = (Real.exp (t n))⁻¹)
    {p : RealTest} {q : ℝ} {σ : Measure EnergyPoint}

local notation "j₀" => j r hν hS ha hl hn hu hv ht he

theorem heatPairs_of_slab (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p)
    (hm : RepresentsMoments Q M) (hq : 0 < q) (h₂ : q < 2) (hy : 0 < line Q 1)
    (hd : ∀ a > (0:ℝ), line Q a ≤ line Q 1 * a ^ (-q))
    (h : Law (spatial Q) σ) {Y : ℕ → Plane → space Q}
    (hY : ∀ n x, Tendsto (fun k => fieldLeg hm (slabTest k (smooth n x) (compact n x)))
      atTop (𝓝 (Y n x).val)) :
    HeatPairs σ (fun n x => j₀ (Y n x)) := by
  intro n m x y s hs
  rw [j_heat_inner r hν hS ha hl hn hu hv ht he hs,
    slab_trace_timeShift_pair hν hS ha hl hp hQ hm (smooth n x) (compact n x)
      (smooth m y) (compact m y) hq h₂ hy hd (hY n x) (hY m y)]
  exact plane_spectrum hν hS hp hQ h hs n m x y

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Trace
