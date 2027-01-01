module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Power
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Cancel

/-! Evaluate the exact delayed equation on the moving pair consisting
of a column and the displacement derivative. The origin of each
member may change with the visited mesh. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold

open Filter Asymptotics Meet Selection.Path Selection.Path.Series
open Move Secant Network
open scoped Topology Ring

variable {X K : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup K] [NormedSpace ℝ K]
local notation "W" => X →L[ℝ] X
local notation "C" => Flow.Column X K
local notation "Y" => Flow.Seq (Flow.Column X K)

variable {l : Filter ℕ} {w : ℕ → ℝ} {k : ℕ} {u : Family ℕ X X}
    {U : Family ℕ X (Flow.Column X K)} {U₀ : (Flow.Column X K)} {V : Family ℕ X (Flow.Seq (Flow.Column X K))}
    {A : Family ℕ X (X →L[ℝ] X)} {M : Family ℕ X ((Flow.Seq (Flow.Column X K)) →L[ℝ] (Flow.Seq (Flow.Column X K)))}
    {P : Family ℕ X (Flow.Seq (X →L[ℝ] X))}

private theorem pair_eval {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : W → E} {p : Family ℕ X E} (U : Family ℕ X C)
    (h : Evaluates l w A f p) :
    Evaluates l w (join U A) (fun x => f x.2) p := by
  refine ⟨h.bounded,fun y hy => (h.value y hy).trans (Agree.eq fun m =>
    Eventually.of_forall fun z => congrArg f ?_)⟩
  exact Secant.linear_jet (ContinuousLinearMap.snd ℝ C W) (join U A ∘ Prod.fst) m y z

variable [CompleteSpace X] [CompleteSpace K]

theorem folded (hw : PositiveScale l w) (hA : BoundedCoeff l A)
    (h₀ : Tendsto (fun n => origin (A n)) l (𝓝 0))
    (hU : BoundedCoeff l U) (hlim : Tendsto (fun n => origin (U n)) l (𝓝 U₀))
    (hM : Evaluates l w A (equation k) M)
    (hP : Evaluates l w A (period_power k) P)
    (hv : BoundedCoeff l V)
    (he : Modulo l w u (Series.apply M V) (Move.read inject U)) :
    Modulo l w u V (Series.apply (Move.read Flow.spread U) P) := by
  have hb := join_bound hU hA
  have ht : Tendsto (fun n => origin (join U A n)) l (𝓝 (U₀,(0:W))) :=
    hlim.prodMk_nhds h₀
  have hread : Evaluates l w (join U A) (fun z => z.1) U :=
    Evaluates.linear (ContinuousLinearMap.fst ℝ _ _) hb
  have hseq := eval_action hw.zero (eval_map Flow.spread hread) (pair_eval U hP)
  refine cancel_evaluation hw hA h₀ (analytic_equation k) (near_unit k) hM hv hseq.bounded
    (he.trans ?_)
  apply Modulo.symm
  refine ((eval_action hw.zero (pair_eval U hM) hseq).close (eval_map inject hread)
    hb ht hw ?_).modulo _
  have hs : Tendsto Prod.snd (𝓝 (U₀,(0:W))) (𝓝 0) := continuous_snd.tendsto _
  filter_upwards [hs.eventually (near_power (K := K) k)] with z hz
  exact hz z.1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold
end
