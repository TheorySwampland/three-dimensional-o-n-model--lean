module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Word.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.Average.External
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.Average.Vacuum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Trace.Clock
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! The same spectral embedding obtained from the trace heat pairs
takes each external real test to the strong limit of its clipped pulse
on the vacuum. This identification fixes its position in the physical net. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Probe.Traces

open Critical Filter MeasureTheory NonGaussian Margin
open Critical.Rotation (EnergyPoint Plane)
open Recovery.Plane (Realization space vacuum)
open Recovery.Plane.Embedding (j)
open Equator.Loop.Time
open Light.Plane (Hilbert time)
open NonGaussian.Harmonic.Spectrum (Law)
open Turn (Event)
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {Q : FieldLaw 2} {M : MomentFamily 2} {hm : RepresentsMoments Q M}
    {σ : Measure EnergyPoint}

theorem external_limit [SigmaFinite σ] {C : ℂ → space Q →L[ℂ] space Q} (h : Clock C (vacuum Q))
    (T : Traces hm) (V : space Q →ₗᵢ[ℂ] E) {J : Lp ℂ 2 σ →ₗᵢ[ℂ] E}
    {X : ℕ → Lp ℂ 2 σ} (hX : ∀ n, ⇑(X n) =ᵐ[σ] spatialFactor n)
    (hj : ∀ n (p : Event), J (Trace.shift p (X n)) = V (C p.1 (T.vector 0 n p.2)))
    (b : Letter) (hb : b.color = 0) :
    Tendsto (fun n => V (T.pulse h b (level_pos n) (vacuum Q))) atTop
      (𝓝 (J (spectralLeg σ b.test))) := by
  let Y := T.vector b.color b.level b.point.2
  have hlim : Tendsto (fun n => T.pulse h b (level_pos n) (vacuum Q)) atTop
      (𝓝 (∫ s : ℝ, b.temporal s • C (s:ℂ) Y)) :=
    average_vacuum_limit h b.temporal_smooth.continuous b.temporal_compact
      (T.measurable b.color b.level b.point.2) (T.real b.color b.level b.point.2)
      (fun n => (n:ℝ)+1) level_pos level_top
  have he : J (spectralLeg σ b.test) = V (∫ s : ℝ, b.temporal s • C (s:ℂ) Y) := by
    rw [(b.spectralLeg_average _ (hX b.level)).2,← J.integral_comp_comm,← V.integral_comp_comm]
    apply integral_congr_ae
    refine .of_forall fun s => ?_
    change J ((b.temporal s : ℂ) • Trace.shift (s,b.point.2) (X b.level)) =
      V ((b.temporal s : ℂ) • C (s:ℂ) Y)
    simp only [map_smul,hj,Y,hb]
  rw [he]
  exact (V.continuous.tendsto _).comp hlim

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {t : ℕ → ℝ} {U : Ultrafilter ℕ} {V : Ultrafilter Light.Index}

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → SpinConfiguration 2} {G : Ξ → Field 2}
    {S : LatticeFamily} {p : RealTest} {z : Spacing → Spacing} {a : ℕ → Spacing}
    (r : Realization ρ ν.toMeasure Q π G (fun n => Recovery.Strong.Mesh.field S z (a n)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (hl : Tendsto (fun n => law ν S z (a n)) atTop (𝓝 Q))
    (hn : Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    (hu : (U : Filter ℕ) ≤ atTop) (hv : (V : Filter Light.Index) ≤ Light.mesh U)
    (ht : Tendsto t atTop atTop) (he : ∀ n, (a n).val = (Real.exp (t n))⁻¹)


variable {q : ℝ} (T : Traces hm)
local notation "V₀" => j r hν hS ha hl hn hu hv ht he
local notation "C₀" => clock r hν hS ha hl hn hu hv ht he
local notation "H₀" => Hilbert hν hv (ht.mono_left hu)

theorem placement (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p)
    (hq : 0 < q) (h₂ : q < 2) (hy : 0 < line Q 1)
    (hd : ∀ x > (0:ℝ), line Q x ≤ line Q 1 * x ^ (-q))
    (h : Law (spatial Q) σ) :
    ∃ (J : Lp ℂ 2 σ →ₗᵢ[ℂ] H₀) (X : ℕ → Lp ℂ 2 σ),
      (∀ n, ⇑(X n) =ᵐ[σ] spatialFactor n) ∧
      ∀ n (p : Event), J (Trace.shift p (X n)) = V₀ (C₀ p.1 (T.vector 0 n p.2)) := by
  have := h.locallyFinite
  have hh := Transfer.heatPairs_chart r hν hS ha hl hn hu hv ht he hp hQ hm
    hq h₂ hy hd h T.reference
  let X (n : ℕ) := (hh.mem h n).toLp _
  have hX (n : ℕ) : ⇑(X n) =ᵐ[σ] spatialFactor n := (hh.mem h n).coeFn_toLp
  have hg := hh.gram h hX
  have ht' := Trace.total (h.cone.mono fun _ hz => hz 0) hX
  refine ⟨hg.isometry ht',X,hX,fun n p => ?_⟩
  rw [clock_intertwines r hν hS ha hl hn hu hv ht he (by simp)]
  exact hg.isometry_apply ht' (n,p)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Probe.Traces
