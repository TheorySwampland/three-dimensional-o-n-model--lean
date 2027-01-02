module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Actual.Trial.Displace
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Conformal.Factor

/-! The displaced word converges coefficientwise in every finite jet. The
argument uses the actual smooth short kernel on separated configurations. -/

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

variable {z₁ z₂ : Spherical.Atlas.Space} {O : Network.Flow.Family}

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

theorem moved_factor (M : ℕ) (z₁ z₂ : Atlas.Space) (t : Point 2) (O : Network.Flow.Family) :
    Short.Cubic.factor M U (Mixed.Magnetic.Slide.moved z₁ z₂ t O) = Short.Cubic.factor M U O := by
  refine congrArg (U.norm M ^ O.1 * ·) ?_
  refine prod_congr rfl fun i _ => ?_
  change U.charge M (O.2 i).pin.2.1.val = U.charge M (O.2 i).first
  cases O.2 i <;> rfl

theorem displaced_word_limit (z₁ z₂ : Atlas.Space) (O : Network.Flow.Family) :
    Tendsto (fun t => F₀ (displace J z₁ z₂ t (word J O)))
      (𝓝[≠] 0) (𝓝 (F₀ (word J O))) := by
  let x := locations O
  let l := label U.spectrum U.seed ∘ colorAt O
  have he (t : Point 2) : F₀ (displace J z₁ z₂ t (word J O)) =
      if Function.Injective (Mixed.Magnetic.Slide.point z₁ z₂ t ∘ x) then Ψ (Short.Cubic.factor M U O) *
        Ψ (Smooth.kernel a M l (region (Mixed.Magnetic.Slide.point z₁ z₂ t ∘ x))) else 0 := by
    rw [displace_word]
    change moment (F₀) (Mixed.Magnetic.Slide.moved z₁ z₂ t O) = _
    rw [Conformal.read_eq U σ,moved_factor]
    rfl
  change Tendsto _ _ (𝓝 (moment (F₀) O))
  rw [Conformal.read_eq U σ]
  by_cases hx : Function.Injective x
  · rw [ite_eq_left hx]
    have hi := Spherical.Mixed.Magnetic.Slide.injective z₁ z₂ hx
    have ht : Tendsto (fun t => Mixed.Magnetic.Slide.point z₁ z₂ t ∘ x) (𝓝[≠] 0) (𝓝 x) :=
      tendsto_pi_nhds.mpr fun i => Spherical.Mixed.Magnetic.Slide.converges z₁ z₂ (x i)
    have h := (Conformal.kernel_continuous σ U.prepared.available l x hx).tendsto.comp ht
    refine (tendsto_const_nhds.mul h).congr' ?_
    filter_upwards [hi] with t h' using ((he t).trans (ite_eq_left h')).symm
  rw [ite_eq_right hx]
  refine tendsto_const_nhds.congr fun t => ?_
  rw [he,ite_eq_right (show ¬Function.Injective (Mixed.Magnetic.Slide.point z₁ z₂ t ∘ x) from
    fun ht => hx (Function.Injective.of_comp ht))]

theorem displaced_limit (z₁ z₂ : Atlas.Space) (x : Space J) :
    Tendsto (fun t => F₀ (displace J z₁ z₂ t x)) (𝓝[≠] 0) (𝓝 (F₀ x)) := by
  induction x using Network.Flow.Mark.word_induction with
  | h O _ => exact displaced_word_limit U σ z₁ z₂ O
  | ha x y hx hy => simp only [map_add]; exact hx.add hy
  | hs d y hy => simp only [map_smul,smul_eq_mul]; exact tendsto_const_nhds.mul hy

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Aperture.Polar
end
