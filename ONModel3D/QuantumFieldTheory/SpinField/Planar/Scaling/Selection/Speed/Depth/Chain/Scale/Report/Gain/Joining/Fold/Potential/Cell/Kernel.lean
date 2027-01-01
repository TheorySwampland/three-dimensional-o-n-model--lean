module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Cell.Path

/-! Recover every coefficient of the block posterior from the actual fine and coarse joint experiment. -/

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

open Actual.Ancestor (jointWeight conditional)
open Actual.Ancestor.Marginal (energySeries energy_succ energy_zero weight)
open Actual.Ancestor.Marginal.Grade (path probe quotient)
open Actual.Update.Power (extensive centralMap)
open Chain.Scale.Report.Gain.Carrier (energy)
open Recovery.Layer.Band.Tree (combine)
open WordJet
open PowerSeries (coeff)
open Meet.Taylor (table kernel response)


variable (y v : ℕ → Pair A s) (M : ℕ)

theorem mixed_eq (d : ℕ) (H V : Layers A) (z : Word A M) :
    mixed hc hq M d H V z = coeff d
      (response ((table q hq (box (combine M m))).posterior (kernel (Meet.Terminal.support hc M)) z)
        (energy H (combine M m)) (central m M V)) :=
  Meet.Coefficient.backward_apply _ _ _ _ _ _

theorem finite_eq (z : Word A M) (n : ℕ) :
    coeff n (quotient
      ((table q hq (box (combine M m))).posterior (kernel (Meet.Terminal.support hc M)) z)
      (energySeries (fun j => (y j).1) (combine M m))
      (children m M (fun j => (v j).1))) = finite hc hq y v n M z := by
  rw [Actual.Ancestor.Marginal.Grade.variable_test _ (energy_zero _ _)]
  simp only [finite,primary,secondary,extract,Pi.add_apply,Finset.sum_apply,Pi.smul_apply,
    children_apply,path_eq,probe_eq,diagonal,mixed_eq,Meet.Taylor.zero]

theorem conditional_eq (w : Word A (combine M m) × Word A M) (n : ℕ) :
    coeff n (conditional
      (jointWeight (table q hq (box (combine M m))) (kernel (Meet.Terminal.support hc M)))
      Prod.snd (fun z => Actual.Ancestor.Marginal.weight (fun j => (y j).1) (combine M m) z.1)
      (fun z => children m M (fun j => (v j).1) z.1) w) = finite hc hq y v n M w.2 := by
  simp only [Actual.Ancestor.Marginal.weight,Actual.Ancestor.Marginal.Grade.conditional_eq]
  exact finite_eq hc hq y v M w.2 n

end Cell

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential
end
