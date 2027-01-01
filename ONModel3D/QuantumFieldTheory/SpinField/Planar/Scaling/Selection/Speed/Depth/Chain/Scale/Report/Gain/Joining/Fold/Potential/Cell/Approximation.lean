module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Cell.Series
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Center.Projection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Quadratic.Summable

/-! Compare a finite posterior with the projection of the sum of its spatial increments in every fixed moment. -/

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
open Chain.Scale.Report.Gain.Carrier (lp_localize)
open Actual.Reverse (normAt)
open Center (observe)
variable {D B : ℝ}

theorem observe_bound {X : Hilbert q} (hk : 1 ≤ k) (h : NormLE q k D X) (M : ℕ) :
    normAt q k (observe hq M X) ≤ D := by
  rw [normAt,Center.observe_eq,partial_expand,canon_sum]
  exact (lp_localize hq hk (box M) h).2

theorem field_bound {X : Hilbert q} (hk : 1 ≤ k) (hd : 0 < δ)
    (h : Source.Bound q k δ D X) :
    NormLE q (2*k) D X := by
  obtain ⟨H,hH,rfl⟩ := h
  simpa only [range_zero,sum_empty,sub_zero,Nat.cast_zero,mul_zero,neg_zero,Real.exp_zero,
    mul_one] using layers_tail (by omega : 2 ≤ 2*k) hd hH 0

theorem truncate {H : Layers A} (hk : 2 ≤ k) (hd : 0 < δ)
    (h : Decays q k δ D (Update.Field.increment H)) (M : ℕ) :
    normAt q k (H M - observe hq M (summed q (Update.Field.increment H))) ≤
      D * exp (-(δ*((M+1:ℕ):ℝ))) := by
  have he := (layers_tail hk hd h (M+1)).reverse
  rw [increment_sum] at he
  have hh := observe_bound hq (by omega) he M
  rw [map_sub] at hh
  have h₀ : observe hq M ((Hilbert.tests q).expand (box M) (H M)) = H M :=
    funext fun x => (Hilbert.sample q hq).average_expand (Subset.refl _) (H M) x
  rwa [h₀] at hh

theorem price_error {H : Layers A} {X : Hilbert q} {d : ℝ}
    (hk : 2 ≤ k) (hd : 0 < d) (hδ : 0 < δ) (a : ℝ)
    (h : Decays q (2*k) δ D (Update.Field.increment H))
    (hx : Source.Bound q k d B
      (X - (summed q (Update.Field.increment H) - a • (Hilbert.tests q).one))) (M : ℕ) :
    normAt q (2*k) (H M - (observe hq M X + a • 1)) ≤
      D * exp (-(δ*((M+1:ℕ):ℝ))) + B := by
  have he := observe_bound hq (by omega) (field_bound (by omega) hd hx) M
  have h₀ := truncate hq (by omega) hδ h M
  refine le_trans ?_ ((Reverse.normAt_sub _ (by omega : 1 ≤ 2*k) _ _).trans (add_le_add h₀ he))
  rw [map_sub,map_sub,map_smul,Center.observe_one]
  exact le_of_eq (congrArg _ (by abel))

end Cell

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential
end
