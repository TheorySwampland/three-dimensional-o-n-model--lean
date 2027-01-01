module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Chain.Unit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Word.Exchange
import Mathlib.Tactic.Linarith

/-! Both the ordinary evaluation and the insertion functional fix the same projection to unit magnetic letters. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Chain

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

open Letter.Period.Magnetic.Short (Cloud origin region locations tags)
open Letter.Period.Magnetic.Short.Free (Fields)
open Smooth (kernel neutral)
open Letter.Period.Magnetic.Germ (specialize)
open Network.Flow (Family)
open Network.Flow.Mark (Exterior Interior moment)
open scoped Matrix

variable (U : Fields a α) (ψ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] RealJet (n+1))
    (u : Fin r → Jet ℂ n)
local notation "Φ" => Pair.jetRead a M (lower a M ψ)
local notation "I₃" => Band.EnergyIndex v 3 3
local notation "E₀" => Short.Cubic.embedding M U Φ w
local notation "T₀" => Short.Cubic.transfer M U Φ

open MeasureTheory
open QFTInfra.Foundation (radius)
local notation "Ψ" => Pair.jetRead a M ψ


local notation "J" => Jet ℂ n
local notation "Z₀" => moment (U.read M Φ)
local notation "I₀" => density p w U ψ u
variable {ψ u} (hu : Moves a M w ψ u)
    {θ : Vector → Jet ℂ n} (hθ : Principal (V := U.spectrum) (f := U.seed) p w ψ u θ)
    (hl : Laws p w U.spectrum U.seed U.ratio (lower a M ψ))
    {O : Family} (ho : Interior O)

open Network.Flow.Mark (Space word)
open Letter.Period.Magnetic.Short (units)
local notation "χ" => (Φ) ∘ U.charge M
variable (ψ u)

theorem uniforms (O : Family) : units (U.charge M) (uniform O) = 1 :=
  prod_eq_one fun _ _ => U.charge_one M

theorem factor_unit (O : Family) : Φ (Short.Cubic.factor M U O) =
    units χ O * Φ (Short.Cubic.factor M U (uniform O)) := by
  rw [Short.Cubic.factor,Short.Cubic.factor,uniforms,mul_one,map_mul,mul_comm]
  simp only [units,Function.comp_apply,map_prod]
  rfl

theorem normalize_form (x : Space J) : U.read M Φ (normalize χ x) = U.read M Φ x := by
  refine normalize_read χ _ (fun O _ => ?_) _
  change Z₀ O = _ * Z₀ (uniform O)
  rw [Fields.read,Short.Free.functional_word,Short.Free.functional_word,
    Short.Free.value,Short.Free.value]
  by_cases he₀ : Function.Injective (locations O)
  · rw [ite_eq_left he₀,ite_eq_left (show Function.Injective (locations (uniform O)) from he₀)]
    rw [Short.moment,Short.moment,uniforms,one_mul,map_mul]
    have he : units χ O = Φ (units (U.charge M) O) := (map_prod Φ _ _).symm
    rw [he,mul_left_comm]
    rfl
  rw [ite_eq_right he₀,ite_eq_right (show ¬ Function.Injective (locations (uniform O)) from he₀),mul_zero]

theorem normalize_pulse (y : Vector) (x : Space J) :
    pulse I₀ y (normalize χ x) = pulse I₀ y x := by
  refine normalize_read χ _ (fun O hw => ?_) _
  have hs := fun {I O : Family} => Recovery.Local.Word.exchange p w U ψ u (I := I) (O := O)
  rw [pulse_leaf I₀ hs y hw,pulse_leaf I₀ hs y (uniform_plain O),uniform_apart]
  split
  · rw [density,density,Function.comp_apply,Function.comp_apply]
    change Φ (Short.Cubic.factor M U O) * _ =
      _ * (Φ (Short.Cubic.factor M U (uniform O)) * _)
    rw [factor_unit,mul_assoc]
    rfl
  rw [mul_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Chain
end
