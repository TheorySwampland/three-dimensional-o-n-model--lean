module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Word.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.Average.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.Average.Exchange
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The symplectic phase against the whole past cone reads as an
ordered exchange of the external magnetic insertion with any local word. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Probe

open UniqueCFT.Modular (localSpace)
open QFTInfra.WightmanAxiom
open Critical.Interaction (Reconstructs)
open Critical.Vacuum (moment)
open Projection (Inside)
open Projection.Inversion (future region)
open scoped InnerProductSpace ComplexConjugate

theorem pair_phase {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {N : VonNeumannAlgebra E} {Ω x : E} {d p q : ℂ}
    (hr : (p,q) ∈ readings N Ω x) (hx : d • x ∈ (localSpace N Ω).symplComp) :
    d * q = conj d * p := by
  obtain ⟨A,hA,he⟩ := hr
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj he
  have hf (c : ℂ) : (conj (c * (conj d * p)) + c * (d * q)).im = 0 := by
    have h := hermitian (c := c) (u := A Ω) (v := star A Ω) (z := x) ⟨A,hA,rfl⟩ hx
    rw [inner_smul_right,inner_add_left,inner_smul_left,inner_smul_left,
      starRingEnd_self_apply,← inner_conj_symm (A Ω) x,h₁,h₂] at h
    refine Eq.trans (congrArg Complex.im ?_) h
    rw [map_mul,map_mul,starRingEnd_self_apply]
    ring
  have hi := hf 1
  have hr' := hf Complex.I
  rw [one_mul,one_mul,Complex.add_im,Complex.conj_im] at hi
  rw [Complex.add_im,Complex.conj_im,Complex.I_mul_im,Complex.I_mul_im] at hr'
  exact Complex.ext (by linarith only [hr']) (by linarith only [hi])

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

theorem Traces.word_exchange {W : JointDistribution 2 (Fin 2)}
    (hM : Reconstructs Q M W) (T : Traces hM.1)
    (hq : 1 < q) (h₂ : q < 2) (hy : 0 < line Q 1)
    (hd : ∀ x > (0:ℝ), line Q x ≤ line Q 1 * x ^ (-q))
    {J : Lp ℂ 2 σ →ₗᵢ[ℂ] E₀} {d : ℂ}
    (hx : ∀ b : Letter, b.color = 0 →
      Tendsto (fun n => j₀ (T.pulse H b (level_pos n) (vacuum Q))) atTop
        (𝓝 (J (spectralLeg σ b.test))))
    (hf : ∀ f : RealTest, Inside future f → d • J (spectralLeg σ f) ∈
      (Vacuum.network D (wedgeCoordinates '' Transfer.past 1)).symplComp) :
    ∀ w, JointField.IsLocalWord region w → ∀ f : RealTest, Inside future f →
      d * moment W (w ++ [(0,JointField.complexify f)]) =
        conj d * moment W ((0,JointField.complexify f)::w) := by
  apply exchange
  intro w hw b hb hF
  exact pair_phase
    (T.readings_mem r hν hS ha hl hn hu hv ht he hp hQ hM hq h₂ hy hd hT htime hball
      hΩ w hw b (hx b hb)) (hf _ hF)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Probe
