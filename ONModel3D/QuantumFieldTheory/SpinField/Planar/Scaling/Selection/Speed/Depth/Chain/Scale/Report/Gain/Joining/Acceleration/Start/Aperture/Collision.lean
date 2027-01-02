module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Aperture.Replace

/-! A coincident exterior word vanishes against every test, including every regularized root and seam and every possible adjoining tensor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Aperture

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

open Letter.Period.Magnetic.Short (locations)
open Network.Flow (Family)
open Network.Flow.Mark (Interior moment)
open MeasureTheory
local notation "J" => Jet ℂ n
local notation "Z₀" => moment (U.read M Φ)
local notation "I₀" => density p w U ψ u
variable (hu : Moves a M w ψ u)
    {θ : Vector → Jet ℂ n} (hθ : Principal (V := U.spectrum) (f := U.seed) p w ψ u θ)
    (hl : Laws p w U.spectrum U.seed U.ratio (Selection.Return.Local.Response.lower a M ψ))
    {O : Family} (ho : Network.Flow.Mark.Interior O)

open Weak (Approach)
open Network.Flow.Mark (Space word)
variable {κ : Type} (F : Network.Flow.Frame κ) (N : Network.Flow.Tuning κ)
    {q₀ : Spherical.Atlas.Space} {δ : ℝ} (hz : ‖q₀‖ = 1) (hδ : 0 < δ)
    (c : ℕ → Jet ℂ n)
local notation "L₀" => U.read M Φ
local notation "H₀" => Chain.pulse I₀
local notation "T₀" => (fun j y => Clip.test (Clip.charge F N j y) L₀ (H₀ y) (c j))
local notation "T₁" => (fun j y => Clip.test (sensor q₀ δ (Clip.width F N j) y) L₀ (H₀ y) (c j))

open Network.Flow (Item Plain)
open Network.Flow.Mark (word_join)
open Spherical.Mixed.Terminal (Same)
variable {l : ℕ} {X Y : Fin l → Item}
local notation "O₁" => (Sigma.mk l X : Family)
local notation "O₂" => (Sigma.mk l Y : Family)
local notation "χ" => U.charge M

local notation "t₀" => Clip.width F N
variable {Ω : Set Vector} (z₀ : Spherical.Atlas.Space)
local notation "K₀" => (fun j y => test (L₀) (H₀) (t₀ j) (t₀ j) (c j) z₀ y)

theorem collision (v : Family) (hn : ¬Function.Injective (locations O)) :
    ¬Function.Injective (locations (Network.Flow.join v O)) := by
  intro h
  apply hn
  intro i j he'
  have hh : Fin.natAdd v.1 i = Fin.natAdd v.1 j := by
    apply h
    simpa only [locations,Network.Flow.join,Fin.append_right] using he'
  exact Fin.natAdd_injective _ _ hh

theorem collision_pair (ho : Plain O) (hn : ¬Function.Injective (locations O)) (y : Vector) :
    L₀ (word J O) = 0 ∧ H₀ y (word J O) = 0 := by
  have he : ∀ {v w' : Family}, Letter.Period.Magnetic.Recovery.Local.Word.Reorders v w' →
      ∀ y, I₀ v y = I₀ w' y :=
    fun h' => Letter.Period.Magnetic.Recovery.Local.Word.exchange p w U ψ u h'
  constructor
  · change moment (L₀) O = 0
    rw [Fields.read,Short.Free.functional_word,Short.Free.value,ite_eq_right hn]
  rw [Chain.pulse_leaf (I₀) he y ho,ite_eq_right (fun h : Chain.Apart y O => hn h.1)]

theorem collision_same (ho : Plain O) (hn : ¬Function.Injective (locations O)) :
    Same (L₀) (word J O) 0 ∧
      ∀ j y, Same (K₀ j y) (word J O) 0 := by
  constructor
  · intro x
    induction x using Network.Flow.Mark.word_induction with
    | h v hv =>
      rw [mul_zero,map_zero,← word_join]
      exact (collision_pair p w U (ψ := ψ) (u := u) (hv.join ho) (collision v hn) 0).1
    | ha x y hx hy => rw [add_mul,add_mul,map_add,map_add,hx,hy]
    | hs d x hx => rw [smul_mul_assoc,smul_mul_assoc,map_smul,map_smul,hx]
  intro j y x
  change test (L₀) (H₀) (t₀ j) (t₀ j) (c j) z₀ y (x * word J O) =
    test (L₀) (H₀) (t₀ j) (t₀ j) (c j) z₀ y (x * 0)
  induction x using Network.Flow.Mark.word_induction with
  | h v hv =>
    obtain ⟨hL,hK⟩ := collision_pair p w U (ψ := ψ) (u := u) (hv.join ho) (collision v hn) y
    rw [mul_zero,map_zero,← word_join,Aperture.test,Clip.test_word _ (L₀) (H₀ y) (c j) (hv.join ho),
      Clip.coefficient,hL,hK,mul_zero,mul_zero,add_zero]
  | ha x y hx hy => rw [add_mul,add_mul,map_add,map_add,hx,hy]
  | hs d x hx => rw [smul_mul_assoc,smul_mul_assoc,map_smul,map_smul,hx]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Aperture
end
