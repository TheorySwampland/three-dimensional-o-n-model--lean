module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Test
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Jet.Motion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Short.Free.Project
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! The calibrated quantities are the actual formal moments on normalized legs. The velocity is the differentiated inverse detector coordinate. -/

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

open Letter.Period.Magnetic.Short (region Cloud locations units tags)
open Letter.Period.Magnetic.Short.Free (Fields)
open Network.Flow (Family)
open Network.Flow.Mark (Interior moment)
open Critical (Spacing)
open Letter.Period.Magnetic.Germ (specialize)
open Smooth (kernel)
open MeasureTheory

variable (U : Fields a α) (ψ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] RealJet (n+1))
    (u : Fin r → Jet ℂ n)

def velocity (a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
    (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F)
    {M n : ℕ} (ψ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] RealJet (n+1)) (i : Fin r) :=
  Jet.dot n (specialize ψ (a.inverse i))

theorem speed (hu : Moves a M w ψ u) : velocity a ψ = u := by
  funext i
  have h := hu.chain (X i)
  rw [sum_eq_single_of_mem i (mem_univ i)] at h
  · rw [StationaryCoordinates.eval,Letter.Period.atRoot_position,pderiv_X_self,
      map_one,map_one,show (1 : RealJet n).val = 1 from rfl,mul_one] at h
    exact h
  intro j _ hj
  rw [pderiv_X_of_ne (Ne.symm hj),map_zero,map_zero,show (0 : RealJet n).val = 0 from rfl,mul_zero]

def depth (O : Family) (i : Fin O.1) : Spacing := ⟨(O.2 i).first,(O.2 i).first_pos⟩
def colorAt (O : Family) (i : Fin O.1) : Fin 2 := (O.2 i).pin.2.2

local notation "Φ" => Pair.jetRead a M (lower a M ψ)
local notation "Ψ" => Pair.jetRead a M ψ

theorem factor_eq (O : Family) :
    (∏ i, unit U ψ (depth O i)) = Ψ (Short.Cubic.factor M U O) := by
  simp only [unit,depth,Short.Cubic.factor,units,map_mul,map_pow,map_prod,prod_mul_distrib,
    prod_const,card_univ,Fintype.card_fin]

theorem moment_eq {O : Family} (ho : Interior O) :
    specialize ψ (moment U.form O) =
      (∏ i, unit U ψ (depth O i)) * ordinary U ψ (region (locations O)) (colorAt O) := by
  have h : specialize ψ (moment U.form O) = moment (U.read M Ψ) O :=
    (U.aligned M Ψ).moment O
  rw [h,Fields.read,Short.Free.functional_word,Short.Free.value,
    ite_eq_left (show Function.Injective (locations O) from ho.2),factor_eq]
  rw [Short.moment,Short.Cubic.factor,map_mul,map_mul,map_pow,mul_assoc]
  rfl

def density (O : Family) :=
  times (Φ (Short.Cubic.factor M U O)) ∘
    source p w U.spectrum U.seed ψ u (region (locations O)) (colorAt O)

def clipped (O : Family) (ε : ℝ) :=
  hard (locations O) (fun i => (O.2 i).first) ε (density p w U ψ u O)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion
end
