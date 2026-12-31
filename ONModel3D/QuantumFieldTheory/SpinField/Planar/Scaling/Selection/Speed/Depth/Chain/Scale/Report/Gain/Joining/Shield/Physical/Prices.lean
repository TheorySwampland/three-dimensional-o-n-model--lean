module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Layout
import Mathlib.Tactic.NormNum

/-! A fixed microscopic price layer above a deeper restart.
The set of priced mothers stays fixed while the number of rows
below them increases. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment


open Finset Filter MeasureTheory Reference Carrier
open UniqueCFT.Report (Law)
open Recovery.Letter (Word)
open Recovery.Layer.Band.Tree (child)
open Growth.Private (Volume)
open Joining.Shield.Frontier (Ordered)
open scoped Classical Topology

open StatisticalMechanics

structure PricesAt (B : Type) (m : ℕ) (Z : Finset Site) where
  factor : ↥Z → Word B m → ℝ
  bounds : ∀ z y, factor z y ∈ Set.Icc (1/2:ℝ) (3/2)

namespace PricesAt

variable {B U : Type} {m : ℕ} {Z : Finset Site} (p : PricesAt B m Z)

def value (y : Site → Word B m) := ∏ z : ↥Z, p.factor z (y z.val)

variable [Fintype B] [Fintype U] [Nonempty U] [MeasurableSpace B] [MeasurableSingletonClass B]
    [MeasurableSpace U] [MeasurableSingletonClass U]

def tilt (L : Layout m) (b : U → B) (k : ℕ) : Joining.Shield.Raw.Tilt (Pattern 2 L.region × L.State B U)
    ((1/2:ℝ)^Z.card) ((3/2:ℝ)^Z.card) where
  factor x := p.value (L.word b k x.2)
  measurable := (measurable_of_finite (fun x : L.State B U => p.value (L.word b k x))).comp measurable_snd
  lower := pow_pos (by norm_num) _
  upper := pow_pos (by norm_num) _
  bounds x := by
    have h₁ (z : ↥Z) := (p.bounds z (L.word b k x.2 z.val)).1
    have h₂ (z : ↥Z) := (p.bounds z (L.word b k x.2 z.val)).2
    have hn : (0:ℝ) ≤ 1/2 := by norm_num
    constructor
    · simpa only [value,prod_const,card_univ,Fintype.card_coe] using
        (prod_le_prod₀ (s := (univ : Finset ↥Z)) (fun _ _ => hn) (fun z _ => h₁ z))
    simpa only [value,prod_const,card_univ,Fintype.card_coe] using
      (prod_le_prod₀ (s := (univ : Finset ↥Z)) (fun z _ => hn.trans (h₁ z)) (fun z _ => h₂ z))

end PricesAt

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
