module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Cell.Central

/-! The limit of finite predictions differs from the field update only by an explicit scalar at each order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential

open Filter Finset MeasureTheory NonGaussian Reference
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Selection.Speed.Depth.Radial.Magnetic.Actual
open Actual.Update (Layers central vary)
open Chain.Scale.Report.Gain.Carrier (Decays)
open scoped Classical

open Meet.Green (discount discount_pos)
open Meet.Reading (positive Hilbert)
open Recovery.Letter.Restart.Symmetry (Group3)
open Chain.Scale.Report.Gain.Carrier (advance)
open Chain.Scale.Report.Gain.Carrier.Feedback (summed)
open Actual.Jet (Fields Laws Solvers Engine Stage Tame input following layers factor_pos maximum maximum_pos factor_le)
open Word.Arm (Sampling)
open Real (exp)
open scoped RealInnerProductSpace Topology


namespace Cell

open Actual.Update.Power (Pair extract center)
open Actual.Jet (Panel curve point discount_power)
open Actual.Update.Ring (Step)
open Actual.Reverse (Row)
open Chain.Scale.Report.Gain.Carrier.Tier (zeroMean)
open Actual.Update.Field (increment_sum)
open Recovery.Letter (Word)

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {s k d n m : ℕ} {q z : Letters A} {K : Channel (width m) A}
    (hc : Meet.Mixing.Interior K) (hq : ∀ S x, 0 < entries q S x)
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {η δ : ℝ}

set_option maxHeartbeats 850000

open Chain.Scale.Report.Gain.Carrier (advance_apply blockSum blockSum_apply full_localize
  canon canon_sum)
open Chain.Scale.Report.Gain.Carrier.Transport (summed_hasSum)
open Chain.Scale.Report.Gain.Carrier.Balance (partialWord partial_expand expand_crop crop
  move_inside child_room)
open Chain.Scale.Report.Gain.Carrier.Tier (decays_sub zeroMean_sum)
open Recovery.Layer.Band.Tree (combine)
open Meet.Reading (Sample)


variable {D B : ℝ}

theorem tendsto {H : Layers A} (hd : 0 < δ)
    (h : Decays z 2 δ D (Update.Field.increment H)) :
    Tendsto (fun n => (Hilbert.tests z).expand (box n) (H n)) atTop
      (𝓝 (summed z (Update.Field.increment H))) := by
  have hu := summed_hasSum (k := 1) hd le_rfl h
  exact (hu.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).congr fun n => increment_sum z H n

theorem scalar [Nonempty A] (hh : Homogeneous q)
    (hz : ∀ S x, 0 < entries z S x) (ht : K.push q = z) (U : Hilbert q)
    (y v : ℕ → Pair A s) (n : ℕ) (hv : (v n).1 = canon hq U)
    (hd : 0 < δ)
    (h₁ : Decays z 2 δ D (Update.Field.increment (primary hc hq v n)))
    (h₂ : Decays z 2 δ B (Update.Field.increment (finite hc hq y v n))) :
    ∃ c : ℝ, summed z (Update.Field.increment (finite hc hq y v n)) =
      advance hh hq ht U +
        summed z (zeroMean z (Update.Field.increment (secondary hc hq y v n))) -
        c • (Hilbert.tests z).one := by
  have h₃ : Decays z 2 δ (B+D) (Update.Field.increment (secondary hc hq y v n)) := by
    have hh := decays_sub (by decide : 1 ≤ 2) h₂ h₁
    rwa [finite,map_add,add_sub_cancel_left] at hh
  obtain ⟨c,he⟩ := zeroMean_sum (k := 1) hd le_rfl h₃
  have ha : Tendsto (fun N => (Hilbert.tests z).expand (box N) (primary hc hq v n N))
      atTop (𝓝 (advance hh hq ht U)) := by
    rw [primary,hv]
    exact coarse_limit hc hq hh hz ht U
  have hw : summed z (Update.Field.increment (finite hc hq y v n)) =
      advance hh hq ht U + summed z (Update.Field.increment (secondary hc hq y v n)) := by
    refine tendsto_nhds_unique (tendsto hd h₂) ((ha.add (tendsto hd h₃)).congr fun N => ?_)
    simp only [finite,Pi.add_apply,← Meet.Correction.expand_apply,map_add]
  refine ⟨-c,?_⟩
  rw [neg_smul,← he,hw]
  abel

end Cell

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential
end
