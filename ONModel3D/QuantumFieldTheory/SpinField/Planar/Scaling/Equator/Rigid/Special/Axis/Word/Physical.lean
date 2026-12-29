module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Word.External

/-! A single spectral placement controls the physical real windows,
the actual time subgroup and both endpoint word limits. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Probe.Traces

open Critical Collision Filter MeasureTheory NonGaussian Margin
open Critical.Rotation (EnergyPoint Plane)
open Recovery.Plane (Realization space vacuum)
open Recovery.Plane.Embedding (j)
open Equator.Loop.Time
open Light.Plane (Hilbert time origin localNet)
open NonGaussian.Harmonic.Spectrum (Law)
open UniqueCFT.Modular.Inclusion (Ground Kinematics)
open UniqueCFT.Geometry.Wedge (Translation ofSpaceTime Motion conjugate)
open UniqueCFT.Entropy.Pulse (planeNet)
open Turn (Event)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {t : ℕ → ℝ} {U : Ultrafilter ℕ} {V : Ultrafilter Light.Index}

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {Q : FieldLaw 2} {π : ℕ → Ξ → SpinConfiguration 2} {G : Ξ → Field 2}
    {S : LatticeFamily} {p : RealTest} {a : ℕ → Spacing}
    (r : Realization ρ ν.toMeasure Q π G (fun n => Recovery.Strong.Mesh.field S (probeUnit ν S p) (a n)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (hl : Tendsto (fun n => law ν S (probeUnit ν S p) (a n)) atTop (𝓝 Q))
    (hn : Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    (hu : (U : Filter ℕ) ≤ atTop) (hv : (V : Filter Light.Index) ≤ Light.mesh U)
    (ht : Tendsto t atTop atTop) (he : ∀ n, (a n).val = (Real.exp (t n))⁻¹)

local notation "j₀" => j r hν hS ha hl hn hu hv ht he
local notation "htU" => ht.mono_left hu

local notation "E₀" => Hilbert hν hv (ht.mono_left hu)
local notation "H" => physical_clock r hν hS ha hl hn hu hv ht he

variable {M : MomentFamily 2} {q : ℝ} {σ : Measure EnergyPoint}
    {D : Ground (Hilbert hν hv (ht.mono_left hu))} {U₀ : Translation (Hilbert hν hv (ht.mono_left hu))}
    (hΩ : D.vacuum = origin hν hv (ht.mono_left hu)) (hT : U₀.Covariant D.net.alg)
    (htime : ∀ s : ℝ, U₀.op (ofSpaceTime s 0 0) = time hν hv (ht.mono_left hu) s)
    (hball : ∀ y : ℂ, ∀ r > 0, localNet hν hv (ht.mono_left hu) (Metric.ball y r) ≤
      planeNet D.net (Metric.ball y r))
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p)

include hΩ hT htime hball hp hQ

theorem physical {hm : RepresentsMoments Q M} (T : Traces hm)
    (hq : 0 < q) (h₂ : q < 2) (hy : 0 < line Q 1)
    (hd : ∀ x > (0:ℝ), line Q x ≤ line Q 1 * x ^ (-q))
    (h : Law (spatial Q) σ) :
    ∃ J : Lp ℂ 2 σ →ₗᵢ[ℂ] E₀, Crossing.InNet D J ∧
      (∀ (s : ℝ) x, J (timePhase s x) = U₀.op (ofSpaceTime s 0 0) (J x)) ∧
      ∀ b : Letter, b.color = 0 →
        Tendsto (fun n => j₀ (T.pulse H b (level_pos n) (vacuum Q))) atTop
          (𝓝 (J (spectralLeg σ b.test))) := by
  have := h.locallyFinite
  obtain ⟨J,X,hX,hj⟩ := T.placement r hν hS ha hl hn hu hv ht he hp hQ hq h₂ hy hd h
  have heq (n) (z : Event) :
      J (Trace.shift z (X n)) = time hν hv htU z.1 (j₀ (T.vector 0 n z.2)) :=
    (hj n z).trans (clock_intertwines r hν hS ha hl hn hu hv ht he (by simp) _)
  refine ⟨J,?_,?_,T.external_limit H j₀ hX hj⟩
  · intro O ho f v hf hc hv' hs
    refine Trace.local_of_translates J (hf.continuous.integrable_of_hasCompactSupport hc)
      hv' hX ?_
    filter_upwards [Trace.developed ho hc hs] with n hn' z hz
    obtain ⟨d,e,y,R,hR,hb,hrect,hsub⟩ := hn' z hz
    rw [heq]
    exact Transfer.local_disk hΩ hT htime hball hR hrect hsub
      (Trace.local_slab r hν hS ha hl hn hu hv ht he hp hQ hm hq h₂ hy hd
        (Transfer.chartSmooth n z.2) (Transfer.chartCompact n z.2) (T.reference n z.2)
        (Transfer.chartInside n z.2 d e hb))
  intro s x
  rw [htime]
  have heq' : J.toContinuousLinearMap.comp (timePhase s).toContinuousLinearMap =
      (time hν hv htU s).comp J.toContinuousLinearMap := by
    apply ContinuousLinearMap.ext_on (Trace.total (h.cone.mono fun _ hz => hz 0) hX)
    rintro _ ⟨⟨n,z⟩,rfl⟩
    change J (timePhase s (Trace.shift z (X n))) =
      time hν hv htU s (J (Trace.shift z (X n)))
    rw [Trace.phase_shift,heq,heq]
    dsimp only
    rw [Complex.ofReal_add,Light.Plane.time_add hν hv htU (by simp) (by simp)]
    rfl
  exact DFunLike.congr_fun heq' x

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Probe.Traces
