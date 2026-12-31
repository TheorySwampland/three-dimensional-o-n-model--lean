module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Finite
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Short.Free.Pair
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! A pair at distance d with both leg units equal to d has value one on the higher jet, before differentiation. -/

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

open Letter.Period.Magnetic.Short (region Cloud)
open Letter.Period.Magnetic.Short.Free (Fields)
open Critical (Spacing)
open UniqueCFT.Rigidity.Arc (realForm)
open Smooth (kernel)

def testPair (d : Spacing) := region (d.val • unitPair)

theorem testPair_separated (d : Spacing) : testPair d ∈ separated 2 :=
  fun _ _ h => unitPair_injective (smul_right_injective _ d.property.ne' h)

variable (U : Fields a α) (ψ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] RealJet (n+1))

local notation "W" => label U.spectrum U.seed

def unit (d : Spacing) := Pair.jetRead a M ψ (U.norm M * U.charge M d.val)

def ordinary (x : Region q) (k : Fin q → Fin 2) :=
  Pair.jetRead a M ψ (kernel a M (W ∘ k) x)

theorem normalized (hn : n+1 ≤ M) (d : Spacing) :
    unit U ψ d ^ 2 * ordinary U ψ (testPair d) (fun _ => 0) = 1 := by
  let φ := Pair.jetRead a M ψ
  have h₁ : φ (U.charge M d.val)^2 * φ (kernel a M (W ∘ fun _ : Fin 2 => 0) (testPair d)) =
      φ (kernel a M (W ∘ fun _ : Fin 2 => 0) (region unitPair)) := by
    have h := congrArg ((realForm (n+1)).val.comp (Separated.evaluate hn ψ))
      (U.projected M 2 (fun _ => 0) unitPair unitPair_injective d)
    rw [map_mul,map_pow] at h
    exact h
  have h₂ := congrArg φ (U.norm_pair M)
  rw [map_mul,map_pow,map_one] at h₂
  rw [unit,ordinary,map_mul,mul_pow,mul_assoc]
  exact (congrArg (φ (U.norm M)^2 * ·) h₁).trans h₂

theorem evaluated (d : Spacing) :
    Jet.project n (unit U ψ d) = Pair.jetRead a M (lower a M ψ) (U.norm M * U.charge M d.val) :=
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion
end
