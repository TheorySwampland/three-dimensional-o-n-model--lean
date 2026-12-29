module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Trace.Target
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer.Plane.Chart
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer.Plane.Crop
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.SlabCost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Prediction

/-! The time-zero vector of a compact magnetic test is localized in
the physical algebra of its coordinate rectangle. The approximating
observables use the original lattice coupling and lattice clock. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Trace

open Critical Collision Filter MeasureTheory NonGaussian Margin
open Critical.Rotation (EnergyPoint Plane)
open NonGaussian.Harmonic.Spectrum (Law)
open Recovery.Plane
open Recovery.Plane.Embedding (j j_heat_inner)
open Equator.Loop.Time
open Light.Plane (Hilbert origin rectangle localNet)
open UniqueCFT.Modular (localSpace)
open Transfer (chartBump chartInside chartSmooth chartCompact)
open scoped ContDiff
open scoped Topology InnerProductSpace

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {ν : State} {Q : FieldLaw 2} {M : MomentFamily 2}
    {π : ℕ → Ξ → SpinConfiguration 2} {G : Ξ → Field 2}
    {S : LatticeFamily} {p : RealTest} {a : ℕ → Spacing}
    (r : Realization ρ ν.toMeasure Q π G (fun n => Recovery.Strong.Mesh.field S (probeUnit ν S p) (a n)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (hl : Tendsto (fun n => law ν S (probeUnit ν S p) (a n)) atTop (𝓝 Q))
    (hn : Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    {U : Ultrafilter ℕ} (hu : (U : Filter ℕ) ≤ atTop)
    {V : Ultrafilter Light.Index} (hv : (V : Filter Light.Index) ≤ Light.mesh U)
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop) (he : ∀ n, (a n).val = (Real.exp (t n))⁻¹)
    {q : ℝ} {σ : Measure EnergyPoint}

local notation "j₀" => j r hν hS ha hl hn hu hv ht he

theorem local_slab (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p)
    (hm : RepresentsMoments Q M) (hq : 0 < q) (h₂ : q < 2) (hy : 0 < line Q 1)
    (hd : ∀ x > (0:ℝ), line Q x ≤ line Q 1 * x ^ (-q))
    {ψ : Plane → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ)
    {Y : space Q} (hY : Tendsto (fun n => fieldLeg hm (slabTest n hψ hc)) atTop (𝓝 Y.val))
    {d e : ℂ} (hs : Transfer.planeComplex '' tsupport ψ ⊆ rectangle d e) :
    j₀ Y ∈ localSpace (localNet hν hv (ht.mono_left hu) (rectangle d e))
      (origin hν hv (ht.mono_left hu)) := by
  obtain ⟨X,_,hX⟩ := slab_trace_real hm hψ hc hY
  refine Transfer.plane_local_of_approximants r hν hS ha hl hn hu hv ht he Y hX ?_
  intro ε hε
  obtain ⟨m,hcst⟩ := (slab_sample_cost r hν hS hp ha hl hQ hm hq h₂ hy hd hψ hc hY hX hε).exists
  obtain ⟨A,hA,hdep⟩ := Transfer.slab_sample_inRect (V := V) hS (probeUnit ν S p) he
    (Set.Subset.refl _) hψ hc (Set.Subset.refl _) hs m
  exact ⟨A,fun j => sample S (probeUnit ν S p) (a j) (slabTest m hψ hc) true,
    fun j => ⟨measurable_sample hS _ _ _ _,hdep j⟩,hA,hcst⟩

include hS ha hl he in
theorem local_readings (hp : p ≠ 0)
    (hq : 0 < q) (h₂ : q < 2) (hy : 0 < line Q 1)
    (hd : ∀ x > (0:ℝ), line Q x ≤ line Q 1 * x ^ (-q))
    (h : Law (spatial Q) σ) :
    ∃ Z : ℕ → Plane → Hilbert hν hv (ht.mono_left hu), HeatPairs σ Z ∧
      ∀ n y (d e : ℂ),
      (∀ x ∈ tsupport (bump n y), (⟨x 1,x 0⟩ : ℂ) ∈ rectangle d e) →
      Z n y ∈ localSpace (localNet hν hv (ht.mono_left hu) (rectangle d e))
        (origin hν hv (ht.mono_left hu)) := by
  have hQ : Q ∈ clusterLaws ν S p := ⟨a,ha,hl⟩
  obtain ⟨_,_,hM,_,_⟩ := Magnetic.reconstructs hν hS hp hQ
  have hn := (cluster_competes hν hS hp hQ).1
  obtain ⟨ρ,hρ,π,G,r⟩ := exists_realization hS hl
  choose Y hY using fun n x => slab_trace_exists hν hS ha hl hp hQ hM.1
    (chartSmooth n x) (chartCompact n x) hq h₂ hy hd
  refine ⟨_,Transfer.heatPairs_chart r hν hS ha hl hn hu hv ht he hp hQ hM.1 hq h₂ hy hd h hY,?_⟩
  intro n x d e hs
  exact local_slab r hν hS ha hl hn hu hv ht he hp hQ hM.1 hq h₂ hy hd
    (chartSmooth n x) (chartCompact n x) (hY n x) (chartInside n x d e hs)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Trace
