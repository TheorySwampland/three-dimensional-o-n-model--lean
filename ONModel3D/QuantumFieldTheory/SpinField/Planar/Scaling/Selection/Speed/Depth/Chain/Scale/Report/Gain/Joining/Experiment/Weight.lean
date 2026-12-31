module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Volume
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Positive
import Mathlib.Tactic.NormNum

/-! The finite product used in the raw trial is the very weight used for
translation. Untilted cells can be retained with factor one. -/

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

namespace Prices

def ofTilt (L : Layout m) (T : Translation.Tilt (Word B m)) (v : ℝ)
    (h : ∀ z ∈ T.zone, ∀ y, (1 + T.u z y v).re ∈ Set.Icc (1/2:ℝ) (3/2)) : Prices L B where
  factor z y := (1 + T.u z.val y v).re
  bounds z y := by
    by_cases hz : z.val ∈ T.zone
    · exact h _ hz _
    rw [T.off _ hz]
    norm_num [Set.mem_Icc]

omit [Nonempty B] [Fintype B] [MeasurableSingletonClass B] in
theorem value_of_tilt {T : Translation.Tilt (Word B m)} {v : ℝ}
    (h : ∀ z ∈ T.zone, ∀ y, (1 + T.u z y v).re ∈ Set.Icc (1/2:ℝ) (3/2))
    (hs : T.zone ⊆ L.leaf) (ht : Translation.Positive T v) (y : Site → Word B m) :
    (ofTilt L T v h).value y = Translation.weight T v y := by
  rw [Translation.weight,ht.product,Complex.ofReal_re]
  unfold value ofTilt
  change (∏ z : ↥L.leaf, (1 + T.u z.val (y z.val) v).re) = _
  have he (S : Finset Site) :
      (∏ z : ↥S, (1 + T.u z.val (y z.val) v).re) = ∏ z ∈ S, (1 + T.u z (y z) v).re :=
    Finset.prod_attach S (fun z => (1 + T.u z (y z) v).re)
  rw [he]
  exact (prod_subset hs (fun z _ hz => by rw [T.off _ hz]; simp)).symm

end Prices

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
