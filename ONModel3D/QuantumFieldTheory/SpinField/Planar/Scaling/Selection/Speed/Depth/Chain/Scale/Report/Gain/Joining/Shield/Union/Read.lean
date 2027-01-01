module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Union.Output
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Union.Bare

/-! The terminal channel with the exact complete tag is the terminal of the labelled recipe. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter

open Finset
open scoped Classical

namespace Activation.Record

open Network Network.Flow MeasureTheory
open Scaling.Selection.Letter.Period.Magnetic (N)
open Scaling.Selection.Letter.Period.Magnetic.Initial (Tested swap)
open Acceleration.Start (Channel damp width_step width_lower width_upper price_damp)
open Slot (price price_pos)

variable {κ W U V : Type} [MeasurableSpace W] [MeasurableSpace U] [MeasurableSpace V]
    {F : Frame κ} {η θ : Wide} {B C K : ℝ} {X Y Z : Finset Site}
    {n k p q : ℕ} {D : Record F W η θ B X} {E : Record F U η θ C Y}
    {R : Record F V η θ K Z} {a b : Wide}

open Precision.Seed (Bare Mark completeTag completeTag_bound measurable_completeTag project)
open Acceleration.Support (Fiber)
open Acceleration.Start (Source drop)

variable {u r : ℝ} (I : Bare F u r X η θ B)

namespace Union

def complete (F : Frame κ) (u r : ℝ) (X : Finset Site) :
    Channel (Mark F u r X) (Fiber F u r X) 1 where
  run w := completeTag w • N.dirac w.2
  test f := by
    simp only [map_smul,_root_.smul_apply,smul_eq_mul,N.eval_dirac]
    exact measurable_completeTag.mul ((Table.measurable f).comp measurable_snd)
  nonneg := zero_le_one
  cost w := by
    rw [norm_smul,Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) (completeTag_bound w) ).trans (N.norm_dirac_le _)

theorem read {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (S : Source F u r θ G) (n k : ℕ) :
    (terminal (marked I) (complete F u r X) n k).push = (I.recipe S).read n k := by
  apply ContinuousLinearMap.ext
  intro x
  apply N.ext
  intro f
  simp only [Channel.push_eval,Bare.recipe,ContinuousLinearMap.comp_apply,drop,project,N.eval_push]
  refine congrArg _ (Table.ext fun w => ?_)
  change N.eval _ (damp F (((marked I).level n k).val-η.val) w.2.val •
    completeTag w • N.dirac w.2) f = _
  rw [map_smul,_root_.smul_apply,map_smul,_root_.smul_apply,N.eval_dirac,
    smul_eq_mul,smul_eq_mul,N.pull_apply,N.pull_apply,id_eq,mul_left_comm]
  rfl

end Union
end Activation.Record

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
