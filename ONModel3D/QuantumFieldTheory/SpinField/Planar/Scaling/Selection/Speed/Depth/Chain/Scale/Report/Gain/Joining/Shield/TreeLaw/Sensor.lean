module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.TreeLaw.Moment

/-! The initial words on the fixed chart come from the genuine
simultaneous sensor. Their joint mass is strictly positive even in
the absence of a quantitative bound for all the words at once. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter

open Finset
open scoped Classical

open MeasureTheory Reference
open UniqueCFT.Report (Law)

namespace Physical.TreeLaw

variable {Ω B : Type} [MeasurableSpace Ω] [Fintype B]
    [MeasurableSpace B] [MeasurableSingletonClass B]
    {m : ℕ} {L : Experiment.Layout m}

theorem sensor_pos (P : Sensor Ω B) (μ : ProbabilityMeasure Ω)
    (S : Finset Site) (x : ↥S → B) :
    0 < entries (P.draw μ) S x := by
  let f (ω : Ω) := ∏ i : ↥S, (P.read ω i.val).mass (x i)
  have hp (ω : Ω) : 0 < f ω := prod_pos fun _ _ => Law.positive ..
  have hb : Bounded f :=
    ⟨Finset.measurable_fun_prod _ (fun i _ => P.measurable i.val (x i)),
      fun ω => (hp ω).le,fun ω => (Law.array fun i : ↥S => P.read ω i.val).le_one x⟩
  rw [P.draw_entries]
  change 0 < ∫ ω, f ω ∂μ.toMeasure
  rw [integral_pos_iff_support_of_nonneg (fun ω => (hp ω).le) (hb.integrable _),
    show Function.support f = Set.univ from Set.eq_univ_of_forall (fun ω => (hp ω).ne'),
    measure_univ]
  exact zero_lt_one

open Recovery.Letter (Word)

attribute [local instance 2000] indexDecidable stopDecidable

theorem sensor_value (P : Sensor Ω (Word B m)) (μ : ProbabilityMeasure Ω)
    (K : ↥L.nodes → Word B m → Law B) (g : (L.Index → B) → ℝ) :
    value (L := L) (entries (P.draw μ) L.leaf) K g =
      ∫ ω, ∑ y : L.Index → B,
        (Law.array (fun z : ↥L.leaf => P.read ω z.val)).mass (root y) *
          term K y * g y ∂μ.toMeasure := by
  have hi (x : ↥L.leaf → Word B m) :
      Integrable (fun ω => (Law.array (fun z : ↥L.leaf => P.read ω z.val)).mass x)
        μ.toMeasure := by
    refine (integrable_const (μ := μ.toMeasure) (1:ℝ)).mono' ?_ (.of_forall fun ω => ?_)
    · exact (Finset.measurable_fun_prod _ (fun i _ => P.measurable i.val (x i))).aestronglyMeasurable
    rw [Real.norm_of_nonneg (Law.positive ..).le]
    exact Law.le_one _ _
  rw [integral_finsetSum _ fun y _ => ((hi (root y)).mul_const _).mul_const _]
  refine sum_congr rfl fun y _ => ?_
  rw [integral_mul_const,integral_mul_const,P.draw_entries]
  rfl

end Physical.TreeLaw

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
