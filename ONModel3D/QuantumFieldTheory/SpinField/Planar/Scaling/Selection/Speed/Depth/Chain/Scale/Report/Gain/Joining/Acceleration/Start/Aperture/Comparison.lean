module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Aperture.Mask
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Aperture.Density
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Physical.Monomial
import Mathlib.Tactic.Abel

/-! The spherical subtraction and the flat subtraction are interchangeable in the whole-space weak limit, even with a diverging sequence of jet coefficients. -/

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

include hz hδ in
theorem cancel (O : Family) (v : ℕ → J) :
    Approach Set.univ (fun j y => offset q₀ δ O (v j) y - Clip.offset F N O (v j) y) 0 := by
  intro μ
  simp only [map_zero,map_sub]
  have hh (j) := offset_total hz hδ O (v j) μ
  have hh' (j) := Clip.offset_total F N O (v j) μ
  refine ⟨.of_forall fun j => (hh j).1.sub (hh' j).1,
    tendsto_const_nhds.congr fun j => ?_⟩
  rw [integral_sub (hh j).1 (hh' j).1,← (hh j).2,← (hh' j).2,sub_self]

include hu hθ hl hz hδ in
theorem compare (d : Space J) :
    Approach Set.univ (fun j y => T₁ j y d - T₀ j y d) 0 := by
  have hx : ∀ {I O : Family}, Letter.Period.Magnetic.Recovery.Local.Word.Reorders I O →
      ∀ y, I₀ I y = I₀ O y :=
    fun h => Letter.Period.Magnetic.Recovery.Local.Word.exchange p w U ψ u h
  induction d using Network.Flow.Mark.word_induction with
  | h v hv =>
    by_cases hs : Function.Injective (locations v)
    · have hh := (density_difference p w U hu hθ hl ⟨hv,hs⟩ F N).sub
        (cancel F N hz hδ v (fun j => c j * Z₀ v))
      rw [sub_zero] at hh
      refine hh.congr (.of_forall fun j => .of_forall fun y => ?_)
      dsimp only
      rw [corrected (Clip.width_pos F N j) L₀ I₀ hx _ ⟨hv,hs⟩,
        Clip.corrected F N L₀ I₀ hx _ _ ⟨hv,hs⟩]
      unfold Selection.Letter.Period.Magnetic.Insertion.clipped Selection.Letter.Period.Magnetic.Insertion.hard
      abel
    have h : Z₀ v = 0 := by
      rw [Fields.read,Short.Free.functional_word,Short.Free.value,ite_eq_right hs]
    unfold moment at h
    refine Approach.zero.congr (.of_forall fun j => .of_forall fun y => ?_)
    dsimp only
    rw [Clip.test_word _ _ _ _ hv,Clip.test_word _ _ _ _ hv,
      Chain.pulse_leaf I₀ hx y hv,ite_eq_right (show ¬Chain.Apart y v from fun a => hs a.1),
      h]
    simp only [Clip.coefficient,mul_zero,add_zero,sub_zero]
  | ha d e hd he =>
    have hh := hd.add he
    rw [add_zero] at hh
    refine hh.congr (.of_forall fun j => .of_forall fun y => ?_)
    simp only [map_add]
    abel
  | hs a d hd =>
    have hh := hd.left a
    rw [mul_zero] at hh
    simpa only [map_smul,smul_eq_mul,mul_sub] using hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Aperture
end
