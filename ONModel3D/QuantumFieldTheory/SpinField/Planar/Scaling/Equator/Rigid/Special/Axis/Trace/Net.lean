module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Trace.Plane
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Trace.Develop
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer.Plane.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Crossing.Power

/-! The original magnetic cluster law supplies a localized single leg
on the physical field space. It is enough to compare spatial algebras
on open disks and identify the ordinary time subgroup. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Trace

open Filter MeasureTheory Critical Collision NonGaussian Margin
open Critical.Rotation (EnergyPoint Plane)
open Equator.Loop.Time.Light (Index mesh)
open Equator.Loop.Time.Light.Plane (Hilbert time localNet origin rectangle)
open NonGaussian.Harmonic.Spectrum (Law)
open UniqueCFT.Modular (localSpace)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Geometry.Wedge (ofSpaceTime Translation)
open UniqueCFT.Entropy.Pulse (planeNet)
open scoped Topology InnerProductSpace

variable {ν : State} {U : Ultrafilter ℕ} {V : Ultrafilter Index} {t : ℕ → ℝ}
    {σ : Measure EnergyPoint}

theorem HeatPairs.disks {hν : IsFreeBoundaryState betaChi ν}
    {hv : (V : Filter Index) ≤ mesh U} {ht : Tendsto t U atTop}
    {P : QFTInfra.Foundation.Point 2 → ℝ} {Z : ℕ → Plane → Hilbert hν hv ht}
    {G : Ground (Hilbert hν hv ht)} {T : Translation (Hilbert hν hv ht)}
    (hh : HeatPairs σ Z) (h : Law P σ)
    (hΩ : G.vacuum = origin hν hv ht) (hT : T.Covariant G.net.alg)
    (he : ∀ s : ℝ, T.op (ofSpaceTime s 0 0) = time hν hv ht s)
    (hD : ∀ y : ℂ, ∀ r > 0, localNet hν hv ht (Metric.ball y r) ≤ planeNet G.net (Metric.ball y r))
    (hl : ∀ n y (d e : ℂ),
      (∀ x ∈ tsupport (bump n y), (⟨x 1,x 0⟩ : ℂ) ∈ rectangle d e) →
      Z n y ∈ localSpace (localNet hν hv ht (rectangle d e)) (origin hν hv ht)) :
    ∃ J : Lp ℂ 2 σ →ₗᵢ[ℂ] Hilbert hν hv ht, Crossing.InNet G J := by
  have := h.locallyFinite
  let X (n : ℕ) := (hh.mem h n).toLp _
  have hX (n : ℕ) : ⇑(X n) =ᵐ[σ] spatialFactor n := (hh.mem h n).coeFn_toLp
  have hg := hh.gram h hX
  have hd := total (h.cone.mono fun _ hz => hz 0) hX
  refine ⟨hg.isometry hd,?_⟩
  intro O ho f u hf hc hu hs
  refine local_of_translates (hg.isometry hd) (hf.continuous.integrable_of_hasCompactSupport hc)
    hu hX ?_
  filter_upwards [developed ho hc hs] with n hn p hp
  obtain ⟨d,e,y,r,hr,hb,hrect,hsub⟩ := hn p hp
  rw [show hg.isometry hd (shift p (X n)) = _ from hg.isometry_apply hd (n,p)]
  exact Transfer.local_disk hΩ hT he hD hr hrect hsub (hl n p.2 d e hb)

variable {Q : FieldLaw 2} {S : LatticeFamily} {p : RealTest} {a : ℕ → Spacing} {q : ℝ}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (hl : Tendsto (fun n => law ν S (probeUnit ν S p) (a n)) atTop (𝓝 Q))
    (hu : (U : Filter ℕ) ≤ atTop) (hv : (V : Filter Index) ≤ mesh U)
    (ht : Tendsto t atTop atTop) (he : ∀ n, (a n).val = (Real.exp (t n))⁻¹)
    {G : Ground (Hilbert hν hv (ht.mono_left hu))}
    {T : Translation (Hilbert hν hv (ht.mono_left hu))}

local notation "hU" => ht.mono_left hu
local notation "H" => Hilbert hν hv hU

include hS ha hl he

theorem physical (hp : p ≠ 0) (hq : 0 < q) (h₂ : q < 2) (hy : 0 < line Q 1)
    (hd : ∀ x > (0:ℝ), line Q x ≤ line Q 1 * x ^ (-q))
    (h : Law (spatial Q) σ) (hΩ : G.vacuum = origin hν hv hU)
    (hT : T.Covariant G.net.alg) (htime : ∀ s : ℝ, T.op (ofSpaceTime s 0 0) = time hν hv hU s)
    (hD : ∀ y : ℂ, ∀ r > 0, localNet hν hv hU (Metric.ball y r) ≤ planeNet G.net (Metric.ball y r)) :
    ∃ J : Lp ℂ 2 σ →ₗᵢ[ℂ] H, Crossing.InNet G J := by
  obtain ⟨_,hh,hlocal⟩ := local_readings hν hS ha hl hu hv ht he hp hq h₂ hy hd h
  exact hh.disks h hΩ hT htime hD hlocal

theorem physical_of_rectangles (hp : p ≠ 0) (hq : 0 < q) (h₂ : q < 2) (hy : 0 < line Q 1)
    (hd : ∀ x > (0:ℝ), line Q x ≤ line Q 1 * x ^ (-q))
    (h : Law (spatial Q) σ) (hΩ : G.vacuum = origin hν hv hU) (htime : ContainsTime G) :
    ∃ J : Lp ℂ 2 σ →ₗᵢ[ℂ] H, Crossing.InNet G J := by
  obtain ⟨_,hh,hlocal⟩ := local_readings hν hS ha hl hu hv ht he hp hq h₂ hy hd h
  exact hh.rectangles h hΩ htime hlocal

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Trace
