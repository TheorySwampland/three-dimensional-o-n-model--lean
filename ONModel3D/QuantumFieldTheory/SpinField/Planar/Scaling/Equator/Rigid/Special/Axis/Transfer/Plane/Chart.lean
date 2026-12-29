module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer.Plane.Order
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Trace.Realization

/-! Spatially reordered slab tests have the original joint heat pairings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer

open Critical Collision Filter MeasureTheory NonGaussian Margin
open Critical.Rotation (EnergyPoint Plane)
open NonGaussian.Harmonic.Spectrum (Law)
open Recovery.Plane
open Recovery.Plane.Embedding (j j_heat_inner)
open Equator.Loop.Time
open scoped Topology ContDiff InnerProductSpace

def chartBump (n : ℕ) (x : Plane) : Plane → ℝ := Trace.bump n x ∘ swap

theorem chartSmooth (n : ℕ) (x : Plane) : ContDiff ℝ ∞ (chartBump n x) :=
  (Trace.smooth n x).comp swap.toContinuousLinearEquiv.contDiff

theorem chartCompact (n : ℕ) (x : Plane) : HasCompactSupport (chartBump n x) :=
  (Trace.compact n x).comp_homeomorph swap.toHomeomorph

theorem chartInside (n : ℕ) (x : Plane) (d e : ℂ)
    (hs : ∀ y ∈ tsupport (Trace.bump n x), (⟨y 1,y 0⟩ : ℂ) ∈ Light.Plane.rectangle d e) :
    planeComplex '' tsupport (chartBump n x) ⊆ Light.Plane.rectangle d e := by
  rintro _ ⟨y,hy,rfl⟩
  change y ∈ tsupport (Trace.bump n x ∘ swap.toHomeomorph) at hy
  rw [tsupport_comp_eq_preimage] at hy
  simpa only [planeComplex,swap_one,swap_zero] using hs (swap y) hy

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

theorem heatPairs_chart (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p)
    (hm : RepresentsMoments Q M) (hq : 0 < q) (h₂ : q < 2) (hy : 0 < line Q 1)
    (hd : ∀ a > (0:ℝ), line Q a ≤ line Q 1 * a ^ (-q))
    (h : Law (spatial Q) σ) {Y : ℕ → Plane → space Q}
    (hY : ∀ n x, Tendsto (fun k => fieldLeg hm (slabTest k (chartSmooth n x) (chartCompact n x)))
      atTop (𝓝 (Y n x).val)) :
    Trace.HeatPairs σ (fun n x => j₀ (Y n x)) := by
  intro n m x y s hs
  rw [j_heat_inner r hν hS ha hl hn hu hv ht he hs,
    slab_trace_timeShift_pair hν hS ha hl hp hQ hm (chartSmooth n x) (chartCompact n x)
      (chartSmooth m y) (chartCompact m y) hq h₂ hy hd (hY n x) (hY m y)]
  simpa only [chartBump,planePair_swap hν hS hp hQ] using Trace.plane_spectrum hν hS hp hQ h hs n m x y

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer
end
