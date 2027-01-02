module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Aperture.Collision
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Aperture.Clear

/-! Choose a proper exterior representative of an arbitrary remote tensor while preserving all final tests, not just the vacuum value. -/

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

variable {v₀ : Family}

def remoteSpace (J₀ : Type) [CommRing J₀] (F : Network.Flow.Frame κ)
    (Ω : Set Vector) (w : Family) : Submodule J₀ (Space J₀) :=
  Submodule.span J₀ {x | ∃ O, Plain O ∧ Remote F Ω w O ∧ x = word J₀ O}

theorem representative {r₀ : Space J} (h : r₀ ∈ remoteSpace J F Ω v₀) :
    ∃ r₁ ∈ fineSpace J F N Ω v₀, Same (L₀) r₀ r₁ ∧
      ∀ᶠ j in atTop, ∀ y ∈ Ω, Same (K₀ j y) r₀ r₁ := by
  induction h using Submodule.span_induction with
  | mem x h =>
    obtain ⟨O,ho,hr,rfl⟩ := h
    by_cases hO : Function.Injective (locations O)
    · obtain ⟨i,hi⟩ := (hr.clear N hO).exists
      let v := smallWord O (unitAt F i)
      let d := (Φ) (ratio (M := M) U O.2 v)
      have hp : word J (⟨O.1,v⟩ : Family) ∈ fineSpace J F N Ω v₀ :=
        Submodule.subset_span ⟨_,hi,rfl⟩
      have h₁ := small_positions O (unitAt F i)
      exact ⟨_,(fineSpace J F N Ω v₀).smul_mem d hp,h₁.static U (ψ := ψ),
        h₁.test p w U (ψ := ψ) (u := u) F N c ho hi.1.1 hr.1 z₀⟩
    obtain ⟨hl,ht⟩ := collision_same p w U (ψ := ψ) (u := u) F N c z₀ ho hO
    exact ⟨0,Submodule.zero_mem _,hl,.of_forall fun j y _ => ht j y⟩
  | zero =>
    exact ⟨0,Submodule.zero_mem _,Same.refl _ _,.of_forall fun _ _ _ => Same.refl _ _⟩
  | add x y _ _ hx hy =>
    obtain ⟨x',hx',hL,hK⟩ := hx
    obtain ⟨y',hy',hL',hK'⟩ := hy
    refine ⟨x'+y',Submodule.add_mem _ hx' hy',?_,?_⟩
    · intro a
      rw [mul_add,mul_add,map_add,map_add,hL a,hL' a]
    filter_upwards [hK,hK'] with j h₁ h₂ t ht a
    rw [mul_add,mul_add,map_add,map_add,h₁ t ht a,h₂ t ht a]
  | smul r x _ hx =>
    obtain ⟨x',hx',hL,hK⟩ := hx
    refine ⟨r • x',Submodule.smul_mem _ _ hx',hL.smul _,?_⟩
    filter_upwards [hK] with j h₁ t ht
    exact (h₁ t ht).smul _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Aperture
end
