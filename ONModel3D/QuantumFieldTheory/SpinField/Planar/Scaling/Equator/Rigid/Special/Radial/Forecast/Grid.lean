module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Forecast.Mixed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert.Column
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Law.Power
import Mathlib.Tactic.Linarith

/-! Realize the observation experiment on the same grid as the
stress tensor. The central radius is allowed to fluctuate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Forecast

open QFTInfra.Foundation Critical NonGaussian MeasureTheory Filter Metric
open Selection.Network.Mobius Selection.Network.Mobius.Table
open Selection.Network.Eliminate.Origin.Cap
open Selection.Network.Eliminate.Origin.Cap.Traction
open Selection.Threshold (Fiber)
open Thermal.Exclusion.Detection.Positive.Cross (Frame)
open Thermal.Dose.Transport.Physical (Heats)
open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open UniqueCFT.Geometry.Wedge (Flow Motion)
open Equator.Peak.Wall.Width (Reading)
open Planar.Stress.Fixed (Observable IsBoundedObservable prediction)
open scoped Topology InnerProductSpace

open Axis.Purity.Insert (Grid Column)
open Thermal.Exclusion.Detection
open Thermal.Exclusion.Detection.Positive.Cross (previous stepped)
open Thermal.Exclusion.Delete.Exterior (time_order)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {hν : IsFreeBoundaryState betaChi ν}
    {u : Ultrafilter ℕ} {t : ℕ → ℝ} (g : Grid hν u t)
    {P : Fiber} {C : Frame P (u : Filter ℕ)}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {j : P.E →ₗᵢ[ℝ] H} {p : ℝ → H →L[ℂ] H} {J : Conjugation H}
    {l : Flow (Motion H)} {N r : ℕ → ℕ} {b A : ℝ} {X : ℕ → Observable}

theorem grid_setup (hn : Tendsto N u atTop)
    (hN : Tendsto (fun i => (N i:ℝ)/Real.exp (t i)) u (𝓝 1)) (hb : 0 < b)
    (hr : Tendsto (fun i => (r i:ℝ)/N i) u (𝓝 b)) (hA : 0 < A)
    (hx : Mixing.Priced ↑u r X A) :
    Setup (g.mesh g.follows_cell (by positivity : 0 ≤ 2*b)) u N r X A := by
  let m := g.mesh g.follows_cell (by positivity : 0 ≤ 2*b)
  have hs : Tendsto (fun i => (m.spacing i).val * N i) u (𝓝 1) := by
    refine hN.congr fun i => ?_
    change _ = (g.a i).val * N i
    rw [g.scale,div_eq_inv_mul]
  refine ⟨g.large,by positivity,hs,?_,hA,hx⟩
  have hm : Tendsto (fun i => (m.radius i:ℝ)/N i) u (𝓝 (2*b)) := by
    have h := (m.scale.mono_left g.large).div hs one_ne_zero
    rw [div_one] at h
    exact h.congr fun i => mul_div_mul_left _ _ (m.spacing i).property.ne'
  filter_upwards [stepped hb (previous hn hb hr),(time_order hn hr hm (by linarith)).1]
    with i hi hi' using ⟨by omega,le_of_lt hi'⟩

def ofGrid (K : Column g)
    (hN : Tendsto (fun i => (N i:ℝ)/Real.exp (t i)) u (𝓝 1))
    (hp : Planes C N j p) (hh : Heats J l p)
    (hb : 0 < b) (hr : Tendsto (fun i => (r i:ℝ)/N i) u (𝓝 b))
    (hA : 0 < A) (hx : Mixing.Priced ↑u r X A) : Experiment u P H where
  ν := ν
  free := hν
  F := g.F
  φ := g.p
  Q := g.Q
  raw := g.raw
  probe := g.probe
  fixed := (Equator.Orbit.fixed_iff_scales hν g.raw g.probe g.cluster).mpr ⟨K.Δ,K.scales⟩
  Δ := K.Δ
  scales := K.scales
  dimension := by
    have hf := (Equator.Orbit.fixed_iff_scales hν g.raw g.probe g.cluster).mpr ⟨K.Δ,K.scales⟩
    have hd := (Equator.Law.dimension_coarse hν g.raw g.probe ⟨g.cluster,hf⟩).1
    rw [Equator.Law.dimension_eq hν g.raw g.probe g.cluster K.scales] at hd
    linarith only [hd]
  system := K.system
  tensor := K.tensor
  stress := K.stress
  W := K.table
  κ := K.step
  M := K.M
  δ := K.δ
  templates := K.templates
  b := b
  mesh := g.mesh g.follows_cell (by positivity)
  N := N
  r := r
  X := X
  A := A
  setup := grid_setup g hp.top hN hb hr hA hx
  ratio := hr
  C := C
  j := j
  p := p
  J := J
  l := l
  heats := hh
  planes := hp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Forecast
end
