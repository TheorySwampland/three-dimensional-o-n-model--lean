module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Value
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Short.Cubic.Word
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! The pointwise collision of a magnetic leg and a neutral label has no lower outputs. Its magnetic output is scalar on both colors. -/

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
open Recovery.Letter.Restart.Symmetry (Group3)
open Letter.Packet.Field.Annulus.Symmetry (halfTurn)
open Short.Spin (rotate vector turn_input reflect exchange rotate_odd rotate_negative rotate_exchange)
open Band (EnergyIndex)
open Smooth (turn neutral outputKernel positions)

local notation "D" => EnergyIndex v 3 Δ

variable (V f) (k : Fin r) (x : Vector)

def pairColumn (a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
    (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F)
    (M : ℕ) (e : ℝ) (l : Fin 2) (j : EnergyIndex v 3 e) :=
  outputKernel a M V j ![label V f l,Smooth.neutral p w k] (pairAt x)

variable {V f x} (hp : Prepared a V f t α) (hx : x ≠ 0)
include hp hx

set_option maxHeartbeats 600000 in
theorem pair_action {e : ℝ} (he₀ : e ≤ 3) (g : Group3) (hg : g.1 = 1)
    (l l' : Fin 2) (y : B)
    (ht : (rotate a M V Δ g).mulVec (vector a M V f l) = y • vector a M V f l') :
    (rotate a M V e g).mulVec (pairColumn p w V f k x a M e l) =
      y • pairColumn p w V f k x a M e l' := by
  let P (i : Fin 2) : Fin 2 → Label s := ![label V f i,Smooth.neutral p w k]
  have h (i : Fin 2) (d : ℕ) : Short.Scaled a M (![y,1] i)
      (turn v r g ((P l i).input d)) ((P l' i).input d) := by
    fin_cases i
    · exact turn_input a M V f hp.available (hp.lower.trans hp.upper) g l l' y ht d
    intro L
    change a.eval M (L (turn v r g ((Smooth.neutral p w k).input d))) =
      1 * a.eval M (L ((Smooth.neutral p w k).input d))
    rw [one_mul]
    exact (Smooth.turn_neutral a M g p w hp.available d k).scalar L
  have hr := Short.Spin.output_turn a M V hp.available he₀ g hg (P l) (P l') ![y,1] h
    (x := positions (pairAt x)) (pair_region hx)
  rw [Fin.prod_univ_two,show (![y,1] : Fin 2 → B) 0 = y from rfl,
    show (![y,1] : Fin 2 → B) 1 = 1 from rfl,mul_one] at hr
  exact hr

theorem pair_odd {e : ℝ} (he₀ : e ≤ 3) (l : Fin 2) :
    (rotate a M V e halfTurn).mulVec (pairColumn p w V f k x a M e l) =
      -pairColumn p w V f k x a M e l := by
  rw [pair_action p w k hp hx he₀ halfTurn rfl l l (-1)
    (by rw [neg_one_smul,rotate_odd a M V f (hp.lower.trans hp.upper)])]
  exact neg_one_smul _ _

theorem low_pair {T e : ℝ} (L : Spectrum s T) (he₀ : e < Δ) (l : Fin 2)
    (j : EnergyIndex v T e) :
    outputKernel a M L j ![label V f l,Smooth.neutral p w k] (pairAt x) = 0 := by
  have he₁ := he₀.le.trans hp.lower
  have he₂ := he₁.trans hp.upper
  have ht := Short.Spin.other_zero a M V hp.full hp.gap he₁ he₀.ne (pair_odd p w k hp hx he₂ l)
  have hh := Short.output_change a M L V ![label V f l,Smooth.neutral p w k] hp.available he₂
    (x := positions (pairAt x)) (pair_region hx) j
  exact hh.trans (sum_eq_zero fun i _ =>
    mul_eq_zero_of_right _ (congrFun ht i))

theorem main_pair : ∃ z : B, ∀ (l : Fin 2) {T : ℝ} (L : Spectrum s T)
    (j : EnergyIndex v T Δ),
    outputKernel a M L j ![label V f l,Smooth.neutral p w k] (pairAt x) =
      z * L.entry a M j ((label V f l).input 0) := by
  have hd := hp.lower.trans hp.upper
  have ho := pair_odd (M := M) p w k hp hx hd 0
  have hr := pair_action (M := M) p w k hp hx hd reflect rfl 0 0 (-1)
    (by rw [neg_one_smul,rotate_negative a M V f hd])
  have hs := pair_action (M := M) p w k hp hx hd exchange rfl 0 1 1
    (by rw [one_smul,rotate_exchange a M V f hd])
  rw [neg_one_smul] at hr
  rw [one_smul] at hs
  obtain ⟨z,hz⟩ := Axis.scalar a M V f (AlgHom.id ℝ B) hp.full hd
    (x := pairColumn p w V f k x a M Δ) ho hr hs
  refine ⟨z,fun l T L j => ?_⟩
  have he : L.entry a M j ((label V f l).input 0) =
      ∑ i : EnergyIndex v 3 Δ, L.entry a M j ((V.layer Δ).column i) *
        V.entry a M i ((label V f l).input 0) :=
    (V.dual Δ).compatible (a.eval M) (a.eval_tail M) le_rfl hd V.outside V.inside
    (L.dual Δ) j ((label V f l).input 0)
  have hh := Short.output_change a M L V ![label V f l,Smooth.neutral p w k] hp.available hd
    (x := positions (pairAt x)) (pair_region hx) j
  refine hh.trans ?_
  rw [he,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  change _ * pairColumn p w V f k x a M Δ l i =
    z * (_ * Short.column a M V Δ (label V f l) i)
  rw [hz,Short.Spin.column_label,mul_left_comm]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion
end
