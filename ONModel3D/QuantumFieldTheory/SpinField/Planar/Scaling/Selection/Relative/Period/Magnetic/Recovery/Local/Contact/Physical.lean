module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Contact.Limit


/-! A leg and its calibrated reference pair have exactly matching singular coefficients in the actual stationary jet. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Contact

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

variable (U : Fields a α) (ψ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] RealJet (n+1))
    (u : Fin r → Jet ℂ n)

open Insertion MeasureTheory
open Critical (Spacing)
open Smooth (positions)

variable {ψ u}
    (hu : Moves a M w ψ u)
    (hl : Laws p w U.spectrum U.seed U.ratio (lower a M ψ))
    {θ : Vector → Jet ℂ n}
    (hθ : Principal (V := U.spectrum) (f := U.seed) p w ψ u θ)


set_option maxHeartbeats 1200000

include hu hl hθ

theorem word_admissible {O : Family} (ho : Interior O) (hq : 2 ≤ O.1) :
    Admissible (locations O) (fun i => (O.2 i).first) (density p w U ψ u O)
      (fun z => θ z * Jet.project n (specialize ψ (moment U.form O))) := by
  obtain ⟨q,O⟩ := O
  change 2 ≤ q at hq
  obtain ⟨q,rfl⟩ := Nat.exists_eq_add_of_le' hq
  let T : Family := ⟨q+2,O⟩
  let P := Pair.jetRead a M (lower a M ψ) (Short.Cubic.factor M U T)
  have hx : Short.region (locations T) ∈ separated (q+2) := ho.2
  have h := (admissible p w U.prepared hu hθ hl hx (colorAt T)
    (fun i => (T.2 i).first) (fun i => (T.2 i).first_pos)).map (times P)
  have he : times P ∘ (fun z => θ z *
      Insertion.weight U.spectrum U.seed ψ (Short.region (locations T)) (colorAt T)) =
      (fun z => θ z * Jet.project n (specialize ψ (moment U.form T))) := by
    funext z
    rw [moment_eq U ψ (O := T) ho,factor_eq,map_mul]
    change P * (θ z * Insertion.weight U.spectrum U.seed ψ (Short.region (locations T)) (colorAt T)) = θ z * (P * Insertion.weight U.spectrum U.seed ψ (Short.region (locations T)) (colorAt T))
    exact mul_left_comm ..
  rw [he] at h
  exact h

def pairDensity (p : Projection z) (w : Letter.Period.Neutral s)
    (U : Fields a α) (ψ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] RealJet (n+1))
    (u : Fin r → Jet ℂ n) (d : Spacing) :=
  times (Jet.project n (unit U ψ d)^2) ∘
    source p w U.spectrum U.seed ψ u (testPair d) (fun _ => 0)

theorem pair_admissible (hn : n+1 ≤ M) (d : Spacing) :
    Admissible (positions (testPair d)) (fun _ => d.val) (pairDensity p w U ψ u d) θ := by
  let c := Jet.project n (unit U ψ d)^2
  have h := (admissible p w U.prepared hu hθ hl (testPair_separated d) (fun _ => 0)
    (fun _ => d.val) (fun _ => d.property)).map (times c)
  have he : times c ∘ (fun z => θ z * Insertion.weight U.spectrum U.seed ψ (testPair d) (fun _ => 0)) =
      θ := by
    funext z
    change Jet.project n (unit U ψ d)^2 *
      (θ z * Jet.project n (ordinary U ψ (testPair d) (fun _ => 0))) = _
    rw [mul_left_comm,← map_pow,← map_mul,normalized U ψ hn,map_one,mul_one]
  rw [he] at h
  exact h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Contact
end
