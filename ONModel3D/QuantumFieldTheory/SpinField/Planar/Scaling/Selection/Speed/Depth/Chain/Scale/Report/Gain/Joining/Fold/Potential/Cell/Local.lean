module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Cell.Estimate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Posterior.Envelope

/-! Replacing the block insertion by a smaller fine box costs only the spatial tail, without a power of the larger radius. -/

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


open Chain.Scale.Report.Gain.Carrier.Balance (NormLE layers_tail)
open Chain.Scale.Report.Gain.Carrier (lp_localize canon_hasSum)
open Actual.Reverse (normAt lift)
open Actual.Update.Ring (combine_mono)
variable {U : Hilbert q} {D : ℝ} {M N : ℕ}

theorem projection_tail (hk : 1 ≤ k) (hd : 0 < δ) (h : Source.Bound q k δ D U) (N : ℕ) :
    NormLE q (2*k) (Source.factor δ*D * exp (-(δ/2*(N:ℝ))))
      (U - (Hilbert.sample q hq).localize (box N) U) := by
  have hc := h.canonical hq hk hd
  have hh := layers_tail (by omega : 2 ≤ 2*k) (half_pos hd) hc (N+1)
  rw [canon_sum,show summed q (canon hq U) = U from
    (canon_hasSum hq U (half_pos hd) (by omega) hc).tsum_eq] at hh
  exact hh.mono (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (neg_le_neg (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.le_succ _)) (half_pos hd).le)))
    (mul_nonneg (Source.factor_pos hd).le h.nonneg))

omit [Fintype A] [MeasurableSingletonClass A] in
theorem block_bound (hh : Homogeneous q) (hk : 1 ≤ k) (h : NormLE q k D U) (m : ℕ) :
    NormLE q k ((box m).card*D) (blockSum hh m U) := by
  have hs := NormLE.sum univ hk (fun u _ => h.shift hh (u : ↥(box m)).val)
  simpa only [blockSum_apply,card_univ,Fintype.card_coe] using hs

theorem central_bound (hh : Homogeneous q) (hk : 1 ≤ k) (hd : 0 < δ)
    (h : Source.Bound q k δ D U) (m N : ℕ) :
    normAt q (2*k) (central m N (canon hq U)) ≤ (box m).card*D := by
  rw [normAt,fine hq hh]
  exact (block_bound hh (by omega : 1 ≤ 2*k)
    (lp_localize hq (by omega) (box N) (field_bound hk hd h)) m).2

theorem central_tail (hh : Homogeneous q) (hk : 1 ≤ k) (hd : 0 < δ)
    (h : Source.Bound q k δ D U) (m : ℕ) (hm : M ≤ N) :
    normAt q (2*k) (central m N (canon hq U) -
      lift (combine_mono m hm) (central m M (canon hq U))) ≤
      (box m).card*(2*Source.factor δ*D*exp (-(δ/2*(M:ℝ)))) := by
  have ht := (projection_tail hq hk hd h N).reverse.chain (projection_tail hq hk hd h M)
    (by omega)
  have he : (Hilbert.tests q).expand (box (combine N m))
      (lift (combine_mono m hm) (central m M (canon hq U))) =
      (Hilbert.tests q).expand (box (combine M m)) (central m M (canon hq U)) :=
    ((Hilbert.tests q).expand_refine (Critical.Cut.box_subset (combine_mono m hm)) (central m M (canon hq U))).symm
  rw [normAt,← (Hilbert.tests q).expand_sub,he,fine hq hh,fine hq hh,← (blockSum hh m).map_sub]
  refine (block_bound hh (by omega : 1 ≤ 2*k) ht m).2.trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  have hu : exp (-(δ/2*(N:ℝ))) ≤ exp (-(δ/2*(M:ℝ))) :=
    Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr hm) (half_pos hd).le))
  refine (add_le_add (mul_le_mul_of_nonneg_left hu
    (mul_nonneg (Source.factor_pos hd).le h.nonneg)) le_rfl).trans_eq ?_
  ring

end Cell

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential
end
