module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Word.Rule
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Word.Ordinary
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Word.Affine
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Contact.Word


/-! Specialize the contact and full response formulas on the low and high stationary sheets, using a common chart and one derivative direction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Word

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
local notation "b" => (width m:ℝ)




open UniqueCFT.Rigidity.Arc (RealJet)
open UniqueCFT.Rigidity.Profile (Vector Cutoff separation radialCut radialCut_cutoff)
open UniqueCFT.Rigidity.Ward (WardLaw pairAt logRadius)
open Letter.Packet.Field.Low (Outer)
open Smooth (Available Label Region separated)
open Letter.Period.Magnetic.Short.Spin (Seed label Prepared)
open NonGaussian (betaChi)
attribute [local instance] jetGroup jetSpace jetComplete

variable {a M} {n q : ℕ} {he : Outer v} {z : Selection.Return.Local.Level s he 3} (p : Projection z)
    (w : Letter.Period.Neutral s) {α : ℝ} {V : Spectrum s 3} {f : Seed v}
    {t : MvPowerSeries (Fin r) ℝ} {ν : Collision.State} {S₀ : LatticeFamily} {g : RealTest}


open UniqueCFT.Rigidity
local notation "Y" => labels p w (label V f)

open Letter.Period.Magnetic.Short (Cloud origin region locations tags)
open Letter.Period.Magnetic.Short.Free (Fields)
open Smooth (kernel neutral)
open Letter.Period.Magnetic.Germ (specialize)
open Network.Flow (Family)
open Network.Flow.Mark (Exterior Interior moment)
open scoped Matrix

variable (U : Fields a α) (ψ : QuotientRing (Fin r) a.drift (M+1) →ₐ[ℝ] RealJet (n+1))
    (u : Fin r → Jet ℂ n)

open Insertion MeasureTheory
open Critical (Spacing)
open Smooth (positions)
open QFTInfra.Foundation (radius)


open Network.Flow (Family Wide Plain)
open Network.Flow.Slot (Room Mass)
open UniqueCFT.Rigidity.Arc (realForm)
open Initial.Place (Valid)
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 1024
set_option maxRecDepth 3000


def actual : Data n := ⟨density p w U ψ u,pairTest p w U ψ u⟩

variable {ψ u} (hu : Moves a (M+1) w ψ u)
    (hl : Laws p w U.spectrum U.seed U.ratio (lower a (M+1) ψ))

include hu hl in
theorem integrable {O : Family} (ho : Interior O) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), Integrable (clipped p w U ψ u O t) := by
  by_cases h : 2 ≤ O.1
  · obtain ⟨θ,hθ⟩ := principal p w ψ u U.prepared
    exact Contact.hard_eventually (Contact.word_admissible p w U hu hl hθ ho h)
  by_cases hz : O.1 = 0
  · exact .of_forall fun t => by
      rw [clipped_empty p w U hu hz]
      exact integrable_zero _ _ _
  have hh : Odd O.1 := by rw [show O.1 = 1 by omega]; exact odd_one
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [clipped_odd p w U ho hh ht]
  exact integrable_zero _ _ _

variable {κ : Type} [Fintype κ] {F : Network.Flow.Frame κ} {δ γ : ℝ} {η : Wide}
    {o : F.Tables} {y : (Fin r → ℝ) → Network.Table.Map F.Tone} {h : Room F δ η γ}
    {φ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] RealJet n}
    (heq : ∀ f, specialize φ f = Jet.project n (specialize ψ f))
    (hn : n ≤ M)
    (S : Link.Sheet hn φ h o y) (T : Link.Sheet (Nat.succ_le_succ hn) ψ h o y)
    (hs : S.form = U.read M ((realForm n).val.comp φ))
    (ht : T.form = U.read (M+1) ((realForm (n+1)).val.comp ψ))

include hu heq hs ht in
theorem realize (hd : Δ < 1) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S₀) (hf : g ≠ 0) (hQ : Q ∈ clusterLaws ν S₀ g) :
    Rule F (Full.printed φ η o y) (Full.printed ψ η o y) (actual p w U ψ u) := by
  have hL := arc_laws U.prepared p w U.positive.le hd hν hS hf hQ n (by omega)
    (lower a (M+1) ψ)
  refine ⟨h.fit,S.invariant,T.invariant,?_,?_,?_,?_,?_,?_⟩
  · intro O hv hp
    rw [ordinary U hn φ S hs hv hp,ordinary U _ ψ T ht hv hp,heq]
  · exact fun _ _ h y => exchange p w U ψ u h y
  · exact fun _ ho _ hx c d => affine p w U hu hL ho hx c d
  · exact fun _ ho => integrable p w U hu hL ho
  · intro O hv hp i r hr hx
    have ho := Network.Flow.Mark.plain_interior h.fit hv.1 hp
    simp only [Data.subtraction,one_smul,ordinary U hn φ S hs hv hp,heq]
    exact Contact.contact_word p w U hu hL (Nat.succ_le_succ hn) ho i hr hx
  intro O hv hp
  have ho := Network.Flow.Mark.plain_interior h.fit hv.1 hp
  simp only [Data.subtraction,ordinary U hn φ S hs hv hp,ordinary U _ ψ T ht hv hp,heq]
  exact hard_word p w U hu hd hν hS hf hQ (Nat.succ_le_succ hn) ho

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Word
end
