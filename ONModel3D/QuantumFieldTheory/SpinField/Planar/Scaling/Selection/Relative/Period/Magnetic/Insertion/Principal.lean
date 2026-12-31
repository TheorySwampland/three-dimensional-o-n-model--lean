module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Cut
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! The same angular coefficient multiplies every magnetic slot, before averaging over its annulus. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion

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
open Short.Spin (Seed label Prepared)
open NonGaussian (betaChi)
attribute [local instance] jetGroup jetSpace jetComplete

variable {a M} {n q : ℕ} {he : Outer v} {z : Level s he 3} (p : Projection z)
    (w : Letter.Period.Neutral s) {α : ℝ} {V : Spectrum s 3} {f : Seed v}
    {t : MvPowerSeries (Fin r) ℝ} {ν : Collision.State} {S₀ : LatticeFamily} {g : RealTest}


open UniqueCFT.Rigidity
local notation "Y" => labels p w (label V f)

open Smooth (neutral outputKernel)
open Band (EnergyIndex)
variable (ψ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] RealJet (n+1))
    (u : Fin r → Jet ℂ n) (hp : Prepared a V f t α)

def Principal (θ : Vector → Jet ℂ n) : Prop :=
  ∀ x ≠ 0, ∀ {T : ℝ} (L : Spectrum s T) (i : Fin 2) (j : EnergyIndex v T Δ),
    Axis.table p w ψ u V f L Δ x i j =
      θ x * Pair.jetRead a M (lower a M ψ) (L.entry a M j ((label V f i).input 0))

include hp

theorem principal : ∃ θ, Principal (V := V) (f := f) p w ψ u θ := by
  classical
  have hs (x : Vector) : ∃ c : Fin r → B, ∀ k, x ≠ 0 → ∀ (i : Fin 2)
      {T : ℝ} (L : Spectrum s T) (j : EnergyIndex v T Δ),
      outputKernel a M L j ![label V f i,Smooth.neutral p w k] (pairAt x) =
        c k * L.entry a M j ((label V f i).input 0) := by
    by_cases hx : x = 0
    · exact ⟨0,fun _ hn => (hn hx).elim⟩
    choose c hc using fun k => main_pair (M := M) p w k hp hx
    exact ⟨c,fun k _ => hc k⟩
  choose c hc using hs
  let φ := Pair.jetRead a M (lower a M ψ)
  refine ⟨fun x => ∑ k, u k * φ (c x k),fun x hx T L i j => ?_⟩
  rw [Axis.table,legJet,sum_mul]
  refine sum_congr rfl fun k _ => ?_
  change u k * φ _ = _ * _
  rw [hc x k hx,map_mul,mul_assoc]

theorem below {T e : ℝ} (L : Spectrum s T) (he : e < Δ) {x : Vector} (hx : x ≠ 0) :
    Axis.table p w ψ u V f L e x = 0 := by
  funext i j
  rw [Axis.table,legJet]
  exact sum_eq_zero fun k _ => by
    rw [low_pair p w k hp hx L he,map_zero]
    exact mul_zero _

variable {ψ u} {θ : Vector → Jet ℂ n} (hθ : Principal (V := V) (f := f) p w ψ u θ)
include hθ

theorem value_at {T : ℝ} (L : Spectrum s T) {x : Region (q+1)} (hx : x ∈ separated (q+1))
    (c : Fin (q+1) → (Fin r ⊕ Fin 2) → Jet ℂ n) (i : Fin (q+1))
    (y : Fin 2 → Jet ℂ n) (hy : c i = spin r n y) {z : Vector} (hz : z ≠ 0) :
    readBand ψ Y L c i Δ y (Axis.resonance v T) x (Axis.table p w ψ u V f L Δ z) =
      θ z * mixed a M Y (lower a M ψ) (q+1) x c := by
  rw [← scalar_slot (lower a M ψ) Y x c i y (θ z) hy,
    ← rows_spin Y _ hp.available L ((hp.lower.trans hp.upper).trans L.cutoff) hx c i (fun _ => rfl)]
  refine congrArg (rows Y (lower a M ψ) L Δ x c i) (funext fun j : EnergyIndex v T Δ => ?_)
  change ∑ l, y l * Axis.table p w ψ u V f L Δ z l j = _
  refine sum_congr rfl fun l _ => ?_
  change _ = Pair.jetRead a M (lower a M ψ) (L.entry a M j ((label V f l).input 0)) * (θ z * y l)
  rw [hθ z hz]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion
end
