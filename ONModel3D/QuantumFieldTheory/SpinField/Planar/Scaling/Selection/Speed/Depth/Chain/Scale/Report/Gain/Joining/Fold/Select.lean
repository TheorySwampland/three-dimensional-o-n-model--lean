module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Orbit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Stride

/-! Linear selections commute with re-expansion at a new physical
base, with the centered substitution and with the action on the
input slot. No limit of the individual lags is needed. -/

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

section
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {p q : Family ℕ X E} {x : ℕ → X}

theorem translate_read (L : E →L[ℝ] F) (h : Translates l w x p q) :
    Translates l w x (Move.read L p) (Move.read L q) := by
  intro j N
  filter_upwards [h j N] with m hm
  refine ((L.isBigO_comp _ _).trans hm).congr_left fun z => ?_
  simp only [map_sub,Move.read,Move.rebase,FormalMultilinearSeries.partialSum,
    FormalMultilinearSeries.changeOriginSeries,_root_.sum_apply,
    FormalMultilinearSeries.changeOriginSeriesTerm_apply,map_sum,
    ContinuousLinearMap.compFormalMultilinearSeries_apply']

theorem close_read (L : E →L[ℝ] F) (h : Close l w p q) :
    Close l w (Move.read L p) (Move.read L q) := by
  intro j N
  refine ((L.isBigO_comp _ _).trans (h j N)).congr_left fun z => ?_
  exact map_sub L _ _

theorem read_transfer (L : E →L[ℝ] F) (q : Family ℕ X E) (u : Family ℕ X X) :
    Move.read L (Move.transfer q u) = Move.transfer (Move.read L q) u := by
  funext n j
  ext1 v
  simp only [Move.read,Move.transfer,FormalMultilinearSeries.comp,
    ContinuousLinearMap.compFormalMultilinearSeries_apply',_root_.sum_apply,
    FormalMultilinearSeries.compAlongComposition_apply,map_sum]

end

theorem stride_right (k d : ℕ) (B : W) (v : Y) :
    stride k d (right B v) = right B (stride k d v) := by
  ext1 i
  rw [stride_apply,right_apply,right_apply,stride_apply]
  rfl

theorem stride_action (k d : ℕ) (A : Family ℕ X W) (V : Family ℕ X Y) :
    Close l w (Move.read (stride k d) (Series.apply (step A) V))
      (Series.apply (step A) (Move.read (stride k d) V)) := by
  refine Close.of_diag fun n j x => ?_
  change stride k d (Series.apply (step A) V n j (fun _ => x)) = _
  rw [apply_diag,apply_diag,productTerm,productTerm,Residue.coeffApply,
    Residue.coeffApply,map_sum]
  exact Finset.sum_congr rfl fun i _ => stride_right k d _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold
end
