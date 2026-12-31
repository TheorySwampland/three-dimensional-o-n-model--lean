module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Sector.Section
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! The representative after transfer consists of an intrinsic
low response and a small term coming from the misplaced
part of the input template. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

open Reference Reference.Boundary Reference.Locality
open Filter Finset Real
open scoped Topology Classical

variable {E U V H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [NormedSpace ℝ H]

namespace Section

variable (a : Section E V) (b : Section U H)
    (Q : E →L[ℝ] U) (S : U →L[ℝ] E)
    (T : E →L[ℝ] E) (R : U →L[ℝ] E) (L : H ≃L[ℝ] H)

def correction := T.comp ((a.loss b S).comp L.symm.toContinuousLinearMap)

def output := a.pull.comp (R.comp b.push + a.correction b S T L)

theorem response (ht : ∀ x, T (S (b.push x)) = R (b.push (L x))) (x : H) :
    a.part T (a.insert b S x) = a.output b S T R L (L x) := by
  change a.pull (T (a.push (a.insert b S x))) =
    a.pull (R (b.push (L x)) + T (a.loss b S (L.symm (L x))))
  rw [L.symm_apply_apply,← ht]
  change _ = a.pull (T (S (b.push x)) + T (a.push (a.insert b S x) - S (b.push x)))
  rw [map_sub]
  congr 1
  abel

theorem output_bound {K : ℝ} (hk : ‖R‖ ≤ K) (hb : ‖b.push‖ ≤ 1)
    (he : ‖a.correction b S T L‖ ≤ 1) :
    ‖a.output b S T R L‖ ≤ ‖a.pull‖ * (K+1) := by
  refine (a.pull.opNorm_comp_le _).trans (mul_le_mul_of_nonneg_left
    ((norm_add_le _ _).trans (add_le_add ?_ he)) (norm_nonneg _))
  exact (R.opNorm_comp_le _).trans
    ((mul_le_of_le_one_right (norm_nonneg _) hb).trans hk)

theorem low_bound {C : ℝ} (hb : ‖b.push‖ ≤ 1) (hd : ‖b.pull‖ ≤ 1) (hr : ‖1-Q.comp R‖ ≤ C) :
    ‖1-b.pull.comp (Q.comp (R.comp b.push))‖ ≤ C := by
  have he : 1-b.pull.comp (Q.comp (R.comp b.push)) =
      b.pull.comp ((1-Q.comp R).comp b.push) := by
    refine ContinuousLinearMap.ext fun x => ?_
    change x - b.pull (Q (R (b.push x))) = b.pull (b.push x - Q (R (b.push x)))
    rw [map_sub,b.identity]
  rw [he]
  exact (b.pull.opNorm_comp_le _).trans ((mul_le_of_le_one_left (norm_nonneg _) hd).trans
    (((1-Q.comp R).opNorm_comp_le _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) hb).trans hr)))

theorem output_close (h : a.Fits b Q) (hb : ‖b.push‖ ≤ 1) (hd : ‖b.pull‖ ≤ 1)
    (hr : ‖1-Q.comp R‖ ≤ 1/4) (he : ‖Q‖ * ‖a.correction b S T L‖ ≤ 1/4) :
    ‖1-(a.read b Q).comp (a.output b S T R L)‖ ≤ 1/2 := by
  have hh : 1-(a.read b Q).comp (a.output b S T R L) =
      (1-b.pull.comp (Q.comp (R.comp b.push))) -
        b.pull.comp (Q.comp (a.correction b S T L)) := by
    refine ContinuousLinearMap.ext fun x => ?_
    change x - a.read b Q (a.pull (R (b.push x) + a.correction b S T L x)) =
      x - b.pull (Q (R (b.push x))) - b.pull (Q (a.correction b S T L x))
    rw [h.lift,map_add,map_add,sub_add_eq_sub_sub]
  rw [hh]
  refine (norm_sub_le _ _).trans ((add_le_add (b.low_bound Q R hb hd hr)
    ((b.pull.opNorm_comp_le _).trans ((mul_le_of_le_one_left (norm_nonneg _) hd).trans
      ((Q.opNorm_comp_le _).trans he)))).trans ?_)
  norm_num

end Section

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
