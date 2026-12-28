module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Delete.Deficit

/-!
# A comparison on two observed regions

We cut the marked observable out of the second graph. A product
upper bound is needed only at that one cut. The comparison on both
graphs after the cut is tested only on the inverse factor.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell

open StatisticalMechanics StatisticalMechanics.PhaseDiagram StatisticalMechanics.LayerBridge
open LayerBridge.Twist Filter
open MeasureTheory hiding average
open scoped Topology

namespace Delete

open Joint

variable {I : Type} [Fintype I] [DecidableEq I] {S T O : Finset I}
    {V W F G H : Table I} {d : ℝ}

theorem variation_le
    (hw : Positive W) (hv : Positive V) (hd : 0 ≤ d)
    (hm : ∀ z, marginal S W z ≤ (1 + d) * marginal S V z)
    (hf : Continuous F) (hb : ∀ z, |F z| ≤ 1) (hh : Continuous H)
    (hsub : average W (fun z => F z * H z) - average V (fun z => F z * H z) =
      average V (fun z => (ratio S W V z - 1) * F z * H z)) :
    |average W (fun z => F z * H z) - average V (fun z => F z * H z)| ≤
      average V (fun z => |H z| * deficit S W V d z) := by
  rw [hsub]
  refine (hv.abs_le ((((ratio_positive hw hv S).cont.sub continuous_const).fun_mul hf).fun_mul hh)
    (hh.abs.fun_mul (continuous_deficit S hw hv d)) (d := 1) ?_).trans_eq (one_mul _)
  intro z
  simp only [one_mul, abs_mul]
  rw [mul_comm _ (|H z|)]
  exact mul_le_mul_of_nonneg_left ((mul_le_of_le_one_right (abs_nonneg _) (hb z)).trans
    (variation hv hd hm z)) (abs_nonneg _)

theorem weighted {W' V' : Table I} {B : Finset I} {C m : ℝ}
    (hw : Positive W) (hv : Positive V) (hg : Positive G)
    (hw' : Positive W') (hv' : Positive V') (he : ∀ z, W' z = G z * W z)
    (he' : ∀ z, V' z = G z * V z)
    (hd : 0 ≤ d) (hm : ∀ z, marginal S W z ≤ (1 + d) * marginal S V z)
    (hr : Reads G O) (hm' : ∀ z, marginal O W' z ≤ (1 + d) * marginal O V' z)
    (hC : 0 ≤ C)
    (hcut : ∀ z, marginal (B ∪ S) V z ≤ C * marginal (B ∪ S) V' z)
    (hf : Continuous F) (hb : ∀ z, |F z| ≤ 1) (hh : Continuous H) (hs : Reads H B)
    (hsub : average W (fun z => F z * H z) - average V (fun z => F z * H z) =
      average V (fun z => (ratio S W V z - 1) * F z * H z))
    (hshift : average W G = average V (fun z => ratio S W V z * G z))
    (hm₀ : 0 ≤ m)
    (hind : ∀ U : Table I, Continuous U → Reads U S →
      average V' (fun z => |H z| * U z) = m * average V' U) :
    |average W (fun z => F z * H z) - average V (fun z => F z * H z)| ≤
      C * (m * (3 * d)) := by
  have hc := continuous_deficit S hw hv d
  have hu := reads_deficit S W V d
  have hl (z) : 0 ≤ deficit S W V d z := (abs_nonneg _).trans (variation hv hd hm z)
  have ha : Reads (fun z => |H z|) B := fun z w h => congrArg abs (hs z w h)
  refine (variation_le hw hv hd hm hf hb hh hsub).trans ?_
  refine (avg_le hv.cont hv'.cont hcut (hh.abs.fun_mul hc)
    (fun z => mul_nonneg (abs_nonneg _) (hl z)) ((ha.mono Finset.subset_union_left).mul
      (hu.mono Finset.subset_union_right))).trans ?_
  rw [hind _ hc hu]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (expected_deficit hw hv hg hw' hv' he he' hshift hd hr hm') hm₀) hC

end Delete

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell
end
