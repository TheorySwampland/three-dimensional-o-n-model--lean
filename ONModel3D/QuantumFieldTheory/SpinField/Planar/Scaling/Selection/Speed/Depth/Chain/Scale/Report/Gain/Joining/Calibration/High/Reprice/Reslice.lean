module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Reprice.Factor

/-! Transfer the price identity at every word to a new width,
even for inputs that cannot be extended to the original width. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Reprice

open Network Network.Flow
open scoped Classical

variable {κ : Type} {F G : Frame κ} {V W : Flow.Family → ℝ}
    {o : F.Tables} {q : G.Tables} {c : ℝ} {η μ : Wide}

theorem put_injective (F : Frame κ) (o : F.Tables) (μ : Wide) :
    Function.Injective (fun x =>
      value F.cost F.period_pos (F.put o μ.width x) μ.width) := by
  intro x y h
  ext i
  have he := congrFun h i.val.val
  dsimp only at he
  rw [F.value_label,F.value_label,F.put_apply,F.put_apply] at he
  exact mul_left_cancel₀ (load_pos F.ratio.property F.cost_pos _ _).ne' he

theorem reslice (hv : Steady F.cost F.period_pos o V) (hw : Steady G.cost G.period_pos q W)
    (hp : G.period = F.period) (hl : G.long = F.long) (ha : G.protect = F.protect)
    {x : Table.Map F.Tone} {y : Table.Map G.Tone}
    (he : value G.cost G.period_pos (G.put q η.width y) η.width =
      weight c (value F.cost F.period_pos (F.put o η.width x) η.width)) (μ : Wide) :
    value G.cost G.period_pos (G.put q μ.width y) μ.width =
      weight c (value F.cost F.period_pos (F.put o μ.width x) μ.width) := by
  funext w
  rw [read_width hw μ η,he,weight,weight,read_width hv μ η,
    factor_same hp hl ha,mul_left_comm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Reprice
end
