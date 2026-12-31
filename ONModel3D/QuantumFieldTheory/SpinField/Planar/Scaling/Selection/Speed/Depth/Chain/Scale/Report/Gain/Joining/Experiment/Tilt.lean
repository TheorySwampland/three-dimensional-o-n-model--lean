module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Rows
import Mathlib.Tactic.NormNum

/-! Each scalar weight depends on the daughters of one microscopic cell.
The support remains explicit for deleting individual factors. -/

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

variable {B U : Type} [Fintype B] [Fintype U] {m i N : ℕ}

variable [Nonempty B] [MeasurableSpace B] [MeasurableSingletonClass B]
    [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {ρ : Tier.Route B (Word B m)} {J : Word B m → Law U} {b : U → B}
    {G : Balance.Book (Word B m) U}
    {L : Layout m}

open StatisticalMechanics NonGaussian

structure Prices (L : Layout m) (B : Type) where
  factor : ↥L.leaf → Word B m → ℝ
  bounds : ∀ z y, factor z y ∈ Set.Icc (1/2:ℝ) (3/2)

namespace Prices

variable (p : Prices L B)

def value (y : Site → Word B m) := ∏ z : ↥L.leaf, p.factor z (y z.val)

def support (z : ↥L.leaf) : Finset L.Index :=
  univ.image fun d => Sum.inl (z,d)

omit [Fintype B] [Fintype U] [Nonempty U] [MeasurableSpace B] [MeasurableSingletonClass B] [MeasurableSpace U]
    [MeasurableSingletonClass U] in
theorem uses (z : ↥L.leaf) :
    Ordered.Uses (support z) (fun x : L.State B U => p.factor z (L.input x z.val)) := by
  intro x y h
  change p.factor z (L.input x z.val) = p.factor z (L.input y z.val)
  rw [L.input_eq x z.property,L.input_eq y z.property]
  exact congrArg (p.factor z) (funext fun d => h (.inl (z,d)) (mem_image.mpr ⟨d,mem_univ _,rfl⟩))

def tilt : Joining.Shield.Raw.Tilt (Pattern 2 L.region × L.State B U)
    ((1/2:ℝ)^L.leaf.card) ((3/2:ℝ)^L.leaf.card) where
  factor x := p.value (L.input x.2)
  measurable := (measurable_of_finite (fun x : L.State B U => p.value (L.input x))).comp measurable_snd
  lower := pow_pos (by norm_num) _
  upper := pow_pos (by norm_num) _
  bounds x := by
    have h₁ (z : ↥L.leaf) := (p.bounds z (L.input x.2 z.val)).1
    have h₂ (z : ↥L.leaf) := (p.bounds z (L.input x.2 z.val)).2
    have hn : (0:ℝ) ≤ 1/2 := by norm_num
    constructor
    · simpa only [value,prod_const,card_univ,Fintype.card_coe] using
        (prod_le_prod₀ (s := (univ : Finset ↥L.leaf)) (fun _ _ => hn) (fun z _ => h₁ z))
    simpa only [value,prod_const,card_univ,Fintype.card_coe] using
      (prod_le_prod₀ (s := (univ : Finset ↥L.leaf)) (fun z _ => hn.trans (h₁ z)) (fun z _ => h₂ z))

end Prices

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
