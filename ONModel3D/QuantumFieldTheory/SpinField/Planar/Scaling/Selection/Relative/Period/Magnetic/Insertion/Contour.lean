module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Along
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! The identity on stationary basis vectors implies the moving identity for every exterior row. For an ordinary exterior it is the centered density. -/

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

open Letter.Period.Magnetic.Short (Cloud origin region locations)
open Letter.Period.Magnetic.Short.Free (Fields)
open Letter.Period.Magnetic.Germ (specialize)
open Letter.Period.Separated (along)
open Network.Flow (Family)
open Network.Flow.Mark (Exterior)
open scoped Matrix

variable (U : Fields a α) (hn : n ≤ M)
    {φ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] RealJet n}
    {ψ : QuotientRing (Fin r) a.drift (M+1) →ₐ[ℝ] RealJet (n+1)}
    (heq : ∀ f, specialize φ f = Jet.project n (specialize ψ f))
local notation "Q₀" => Letter.Period.Separated.Quotient a.drift M
local notation "π₀" => Letter.Period.Separated.project a.drift M
local notation "ρ₀" => along hn φ
local notation "Φ" => Pair.jetRead a (M+1) (lower a (M+1) ψ)
local notation "E₀" => Short.Cubic.embedding (J := Q₀) M U π₀ w
local notation "E₁" => Short.Cubic.embedding (M+1) U Φ w
local notation "I₃" => Band.EnergyIndex v 3 3

variable {W₀ : Matrix (Fin r) (Fin r) (Letter.Period.Separated.Quotient a.drift M)}
    {y : Fin r → Letter.Period.Separated.Quotient a.drift M} (u : Fin r → Jet ℂ n)

private theorem restrict_row {ι κ : Type} [Fintype ι] [Fintype κ] {J L : Type}
    [CommRing J] [CommRing L] (ρ : J →+* L)
    {x : ι → J} {Z : Matrix ι (Fin r) J} {y : κ → J} {W : Matrix κ (Fin r) J}
    (h : ∀ t, x ⬝ᵥ (Z *ᵥ t) = y ⬝ᵥ (W *ᵥ t)) (t : Fin r → L) :
    (ρ ∘ x) ⬝ᵥ (Z.map ρ *ᵥ t) = (ρ ∘ y) ⬝ᵥ (W.map ρ *ᵥ t) := by
  rw [Matrix.dotProduct_mulVec,Matrix.dotProduct_mulVec]
  refine congrArg (· ⬝ᵥ t) (funext fun j => ?_)
  have he := h (Pi.single j 1)
  rw [Matrix.mulVec_single_one,Matrix.mulVec_single_one] at he
  simpa only [Matrix.vecMul,Function.comp_apply,Matrix.map_apply,dotProduct,Matrix.col,
    map_sum,map_mul,Matrix.transpose_apply] using congrArg ρ he

include heq

theorem along_paired {z : I₃ → Q₀}
    (h : ∀ t, y ⬝ᵥ (W₀ *ᵥ t) = z ⬝ᵥ (E₀ *ᵥ t)) :
    (ρ₀ ∘ y) ⬝ᵥ ((ρ₀).mapMatrix W₀ *ᵥ u) = (ρ₀ ∘ z) ⬝ᵥ (E₁ *ᵥ u) := by
  have hr := restrict_row ρ₀ h u
  have he : (E₀).map ρ₀ = E₁ := by
    ext i j
    exact along_embedding w U hn heq i j
  rw [he] at hr
  exact hr

set_option maxHeartbeats 700000 in
theorem along_density {O : Family} (ho : Exterior O)
    (h : ∀ t, y ⬝ᵥ (W₀ *ᵥ t) = Short.Cubic.row (J := Q₀) M U π₀ O ⬝ᵥ (E₀ *ᵥ t)) :
    (ρ₀ ∘ y) ⬝ᵥ ((ρ₀).mapMatrix W₀ *ᵥ u) = density p w U ψ u O 0 := by
  have hr := along_paired w U hn heq u h
  have he : ρ₀ ∘ Short.Cubic.row (J := Q₀) M U π₀ O = Short.Cubic.row (M+1) U Φ O :=
    funext (along_row U hn heq ho)
  rw [he] at hr
  exact hr.trans (source_row p w ψ u U ho).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion
end
