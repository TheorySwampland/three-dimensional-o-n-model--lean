module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Actual.Trial.Continuity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Actual.Trial.Normal

/-! Recover an arbitrary remote state by moving only its missing points.
The local weighted test has a fixed pole and an unchanged output word. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Aperture.Polar
open Selection.Letter.Period.Magnetic Selection.Letter.Period.Magnetic.Insertion
open Selection.Return.Local Selection.Return.Local.Response
open Letter.Period.Magnetic.Axis Letter.Period.Magnetic.Axis.Mixed

open Critical Reference Reference.Action Reference.Action.Series
open Letter.Packet.Field
open Letter.Packet.Field.Low (Setup)
open Letter.Period (StationaryCoordinates)
open Letter.Center (reading)
open Meet.Restart.Layer (shiftMap)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open UniqueCFT.Rigidity.Arc (QuotientRing Jet)
open Module MvPowerSeries Finset
open LocalTest (regular blend)
open Band.Path (amount amount_mono amount_nonneg pathRate pathRate_nonneg)
open Band (Frame Spectrum)
open Digit.Hole (ShiftedTail radius)
open Filter
open scoped Classical Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m r : ℕ} {v : Model Q Δ m A}
    {s : Setup v r}
    (a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F)
    (M : ℕ)

local notation "R" => MvPowerSeries (Fin r) ℝ
local notation "Test" => Series (Fin r) (regular v.fixed)
local notation "B" => QuotientRing (Fin r) a.drift M
local notation "S" => shiftMap v.fixed v.homogeneous
open UniqueCFT.Rigidity.Arc (RealJet)
open UniqueCFT.Rigidity.Profile (Vector Cutoff separation radialCut radialCut_cutoff)
open UniqueCFT.Rigidity.Ward (WardLaw pairAt logRadius)
open Letter.Packet.Field.Low (Outer)
open Smooth (Available Label Region separated)
open Short.Spin (Seed label Prepared)
open NonGaussian (betaChi)
attribute [local instance] jetGroup jetSpace jetComplete

variable {a M} {n q : ℕ} {he : Outer v} {z : Level s he 3} (p : Projection z)
    (w : Letter.Period.Neutral s) {α : ℝ} {V : Spectrum s 3} {f : Seed v}
    {t : MvPowerSeries (Fin r) ℝ} {ν : Collision.State} {S₀ : LatticeFamily} {g : RealTest}


open UniqueCFT UniqueCFT.Rigidity
open Smooth (positions)
open Ward (flow flow_fixed dilation_scale)
open Letter.Period.Magnetic.Short.Free (Fields)
variable (U : Fields a α) {ψ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] RealJet (n+1)}
    {u : Fin r → Jet ℂ n}

local notation "W" => labels p w (label U.spectrum U.seed)
local notation "φ" => Selection.Return.Local.Response.lower a M ψ
local notation "Φ" => Pair.jetRead a M φ

open Short (Cloud region locations)
open Network.Flow (Family Plain)
open Network.Flow.Mark (word)
open Spherical.Atlas (change openDomain)
open Spherical.Mixed (scale place lift induced)
open Spherical.Mixed.Magnetic (Valid Compatible allowed)


local notation "χ" => U.charge M
local notation "J" => Jet ℂ n
local notation "I₀" => density p w U ψ u
local notation "L₀" => U.read M Φ

variable (σ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] RealJet n)
local notation "Ψ" => Pair.jetRead a M σ


open Spherical
open Network.Flow.Mark (Space moment)
open QFTInfra.Foundation (Point)
attribute [local instance] Conformal.jetContinuousMul
local notation "F₀" => U.read M (Ψ)


open Spherical.Mixed.Magnetic (allowed)
open Letter.Period.Magnetic (N)
open Network
variable {I : Type} [MeasurableSpace I]
    {m₀ : N I} {A₀ : Set I} {B₀ : ℝ}
    (z₁ z₂ : Atlas.Space) (X : I → Space (Jet ℂ n)) (c : I → ℝ)
    (μ : Module.Dual ℝ (Jet ℂ n)) (e : Space (Jet ℂ n))
local notation "e₀" => (fun t => displace J z₁ z₂ t e)

omit [MeasurableSpace I] in
theorem spectator (i : I) (hx : X i ∈ allowed J z₁ z₂) :
    Tendsto (fun t => c i * μ (F₀ (X i * e₀ t))) (𝓝[≠] 0)
      (𝓝 (c i * μ (F₀ (X i * e)))) := by
  have h := displaced_limit U σ z₁ z₂ (X i * e)
  simp only [map_mul (displace J z₁ z₂ _),fixed _ hx] at h
  exact tendsto_const_nhds.mul (μ.continuous_of_finiteDimensional.continuousAt.tendsto.comp h)

theorem spectator_limit {f : Point 2 → Table.Map I}
    (hs : MeasurableSet A₀)
    (hm : ∀ u : Table.Map I, (∀ i ∈ A₀, u i = 0) → N.eval I m₀ u = 0)
    (hx : ∀ i ∈ A₀, X i ∈ allowed J z₁ z₂)
    (hf : ∀ i ∈ A₀, f 0 i = c i * μ (F₀ (X i * e)))
    (ht : ∀ᶠ t in 𝓝[≠] (0 : Point 2), ∀ i ∈ A₀, f t i = c i * μ (F₀ (X i * e₀ t)))
    (hb : 0 ≤ B₀)
    (hu : ∀ᶠ t in 𝓝[≠] (0 : Point 2), ∀ i ∈ A₀, ‖f t i‖ ≤ B₀) :
    Tendsto (fun t => N.eval I m₀ (f t)) (𝓝[≠] 0) (𝓝 (N.eval I m₀ (f 0))) := by
  refine normal_on hs hm hb hu fun i hi => ?_
  rw [hf i hi]
  exact (spectator U σ z₁ z₂ X c μ e i (hx i hi)).congr'
    (ht.mono fun _ hh => (hh i hi).symm)

theorem recover_equality {J' : Type} [CommRing J'] (z₁ z₂ : Atlas.Space) (e : Space J')
    {a b : Space J' → ℝ}
    (ha : Tendsto (fun t => a (displace J' z₁ z₂ t e)) (𝓝[≠] 0) (𝓝 (a e)))
    (hb : Tendsto (fun t => b (displace J' z₁ z₂ t e)) (𝓝[≠] 0) (𝓝 (b e)))
    (he : ∀ x ∈ allowed J' z₁ z₂, a x = b x) : a e = b e :=
  tendsto_nhds_unique ha (hb.congr' ((show ∀ᶠ t in 𝓝[≠] (0 : Point 2), t ≠ 0 from self_mem_nhdsWithin).mono fun _ ht =>
    (he _ (supported ht e)).symm))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Aperture.Polar
end
