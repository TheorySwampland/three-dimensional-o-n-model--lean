module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Euclidean.Source
import Mathlib.Tactic.Positivity

/-! The uniform degree estimate of the chart can be raised
to pay for a fixed menu, without changing any insertion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Euclidean

open Filter
open scoped Topology


open scoped Classical ENNReal
open Network Network.Flow
open Network.Flow.Slot (Mass Local)

open Stress.Fixed.Construction.Mesh.Root (embed)
open Support (Space Fiber Carrier)
variable {κ : Type} {F : Frame κ} {u v r : ℝ} {η θ : Wide} {X : Finset Site}

open scoped Classical
open ContinuousLinearMap (fst snd)
variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] {n : ℕ}

variable {C K : ℝ}

open Network.Eliminate (low)
open Calibration.High (Supply)
variable [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} {Δ p d : ℝ} [FiniteDimensional ℝ (low Q Δ p)]
    (X₀ : Supply κ Q Δ p d u η)

open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Acceleration.Bundle (Activity Sheet)
open Network.Flow.Slot (scale)
open Lag (Collar)

variable {M a β m w : ℕ} {H δ q P D : ℝ}

local notation "E" => Mass X₀.F u
local notation "L" => low Q Δ p
local notation "B" => X₀.F.ratio.val

open Precision.Count (Connected)

def raise (I : Start.Insertion F u r X η θ K) (h : K ≤ C) :
    Start.Insertion F u r X η θ C where
  run := I.run
  one := I.one.trans h
  room := I.room
  test := I.test
  support := I.support
  cost a ha hb i w := (I.cost a ha hb i w).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (zero_le_one.trans I.one) h _)
      (add_nonneg (Nat.cast_nonneg _) (Start.cost_nonneg _ _)))

def operations (C : ℝ) (hH : 0 ≤ H)
    (I : ∀ X, Connected H X → Start.Insertion F (r*(1/2+δ)) r X η θ K) :
    Operations F r H δ η θ C where
  bound := max K (max C (2*Real.exp θ.val))
  one := (I _ (Register.singleton_connected hH 0)).one.trans (le_max_left _ _)
  column := (le_max_left _ _).trans (le_max_right _ _)
  size := (le_max_right _ _).trans (le_max_right _ _)
  room := (I _ (Register.singleton_connected hH 0)).room
  insertion X h := raise (I X h) (le_max_left _ _)


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Euclidean
end
