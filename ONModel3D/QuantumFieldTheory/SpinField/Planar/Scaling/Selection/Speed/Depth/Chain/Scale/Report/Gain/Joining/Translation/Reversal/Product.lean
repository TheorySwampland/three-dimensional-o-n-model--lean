module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Cover
import Mathlib.Tactic.Ring

/-! The exact power of the parameter is retained even when a pure scalar object overlaps the selected support. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal

open Reference Finset
open Acceleration.Register
open Vacuum (blocks cover)
open scoped Classical Topology

variable {K E : Type} [_root_.Field K] [AddCommGroup E] [Module K E]
    {t : K} {a : Finset Site → K} {f : Finset Site → E} {X Y U : Finset Site}

def convolution (t : K) (a : Finset Site → K) (f : Finset Site → E) (X : Finset Site) :=
  ∑ Y ∈ X.powerset, marginal t a X Y • f Y

theorem product_evaluate (t : K) (a : Finset Site → K) (f : Finset Site → E) (U : Finset Site) :
    pressure t a U • evaluate t f U = evaluate t (convolution t a f) U := by
  rw [pressure,evaluate,smul_sum]
  simp only [sum_smul]
  rw [covering U (fun Y Z => (t^Z.card * a Z) • (t^Y.card • f Y)),evaluate]
  refine sum_congr rfl fun X _ => ?_
  rw [convolution,smul_sum]
  refine sum_congr rfl fun Y _ => ?_
  rw [marginal,sum_smul,smul_sum]
  refine sum_congr rfl fun Z hZ => ?_
  have hh : X.card ≤ Y.card + Z.card := by
    rw [← (mem_filter.mp hZ).2]
    exact card_union_le ..
  rw [smul_smul,smul_smul,← mul_assoc,← pow_add,Nat.add_sub_of_le hh,pow_add]
  congr 1
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal
end
