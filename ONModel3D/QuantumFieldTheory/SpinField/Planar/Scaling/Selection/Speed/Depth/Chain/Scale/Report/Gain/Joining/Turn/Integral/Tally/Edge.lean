module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Integral.Tally.Count

/-! Move a common scalar through the point and vacuum series at the original measured table. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Integral.Tally

open Network Network.Flow MeasureTheory
open Network.Flow.Frame (unit)
open scoped Classical
variable {κ : Type} {F : Frame κ} {T : Tuning κ} {W : Flow.Family → ℝ}
    {o : F.Tables} {P : Type} [MeasurableSpace P]
    {i j : Fin F.ends.count} {c b : Fin 2}

variable (hq : F.Paid T F.bound)

include hq

theorem point (G : F.Quantity o ℕ) (hG : G.weight = Weight.one) (r : ℝ)
    (he : ∀ n, W (F.pointChain T i c n) = r * W (F.pointChain T j b n)) :
    (F.husks T G hG).form W (F.sample T i c) =
      r * (F.husks T G hG).form W (F.sample T j b) := by
  have hh (k : Fin F.ends.count) (d : Fin 2) :
      Paid (F.read o (F.husk T) (F.measurable_husk T)) F.remain (F.sample T k d) :=
    diagram _ _ _ _ (zero_le_one.trans (expense_nonneg _ _)) (hq.point k d)
  exact count G hG (hh i c) (hh j b) r he

theorem crown (o : F.Tables) (r : ℝ)
    (he : ∀ n, W (F.vacantChain i n) = r * W (F.vacantChain j n)) :
    (F.crest o i false).form W (vacant,unit) = r * (F.crest o j false).form W (vacant,unit) := by
  have hh (k : Fin F.ends.count) :
      Paid (F.read o (F.crown k) (F.measurable_crown k)) Weight.one (vacant,unit) :=
    diagram _ _ _ _ le_rfl (fun n => (hq.vacuum k n).trans_eq (mul_one _).symm)
  exact count (F.flat o) rfl (hh i) (hh j) r he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Integral.Tally
end
