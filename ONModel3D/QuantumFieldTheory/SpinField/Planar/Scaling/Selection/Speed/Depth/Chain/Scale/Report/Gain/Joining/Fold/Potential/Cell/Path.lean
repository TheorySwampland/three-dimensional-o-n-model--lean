module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Cell.Panel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Cell.Signal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Cell.Link
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Marginal.Energy

/-! The original physical energy and the block of children give exactly the curves used in the finite solve. -/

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


variable (y v : ℕ → Pair A s)

omit [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem path_eq (n M : ℕ) (t : ℝ) :
    path n (energySeries (fun j => (y j).1) M) t = energy (curve y n t).1 M := by
  change _ = extensive A M (curve y n t).1
  rw [curve,Prod.fst_sum,map_sum]
  funext x
  rw [path,Actual.Ancestor.Marginal.Grade.curve,← Fin.sum_univ_eq_sum_range,Finset.sum_apply]
  refine sum_congr rfl fun i _ => ?_
  rw [Prod.smul_fst,map_smul,Pi.smul_apply,smul_eq_mul,energy_succ]
  rfl

def children (m M : ℕ) (V : ℕ → Layers A) (x : Word A (combine M m)) : Direction :=
  PowerSeries.mk fun i => central m M (V i) x

omit [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem children_apply (m M : ℕ) (V : ℕ → Layers A) (x : Word A (combine M m)) (n : ℕ) :
    coeff n (children m M V x) = central m M (V n) x := PowerSeries.coeff_mk _ _

omit [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem probe_eq (m M n : ℕ) (t : ℝ) :
    probe n (children m M (fun j => (v j).1)) t = central m M (signal v n t).1 := by
  change _ = centralMap A m M (signal v n t).1
  rw [signal,Prod.fst_sum,map_sum,probe,← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun i _ => ?_
  rw [Prod.smul_fst,map_smul]
  exact congrArg (t^i.val • ·) (funext fun x => children_apply m M _ x i.val)

end Cell

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential
end
