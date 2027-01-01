module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Source.Compact

/-! At nonzero arity a table entry is a continuous linear functional on the entire sheet. Its norm is controlled by the chart load. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Survey.Regularity

open Critical (Spacing)
open QFTInfra.Foundation (Config)
open Joint.Detect (tiny)
open Filter
open scoped Classical Topology

variable {κ : Type} {F : Frame κ} {η : Wide} {n : ℕ} {S : Set (Config 2 n)}

def entry (F : Frame κ) (η : Wide) (w : Family) : F.Tables →ₗ[ℝ] ℝ where
  toFun t := load F.ratio.val F.cost η.val w *
    out t (η.width,shrink F.ratio.val F.period F.period_pos w)
  map_add' _ _ := by rw [out_add,mul_add]
  map_smul' _ _ := by rw [out_smul,RingHom.id_apply,smul_eq_mul,mul_left_comm]

theorem bound (w : Family) (t : F.Tables) :
    ‖entry F η w t‖ ≤ load F.ratio.val F.cost η.val w * ‖t‖ := by
  have hp := load_pos F.ratio.property F.cost_pos η.val w
  rw [Real.norm_eq_abs]
  change |load _ _ _ _ * out t _| ≤ _
  rw [abs_mul,abs_of_pos hp]
  exact mul_le_mul_of_nonneg_left (out_bound _ _) hp.le

def reading (F : Frame κ) (η : Wide) (w : Family) : F.Tables →L[ℝ] ℝ :=
  (entry F η w).mkContinuous _ (bound w)

theorem chart {o : F.Tables} {X : Type} (x : (X → ℝ) → Table.Map F.Tone)
    (c : Fin n → Fin 2) (d : Spacing) (hn : n ≠ 0) (v : Config 2 n) :
    reading F η (tiny (raw c v) d) ∘ (F.put o η.width ∘ x) =
      Mark.datum o η x (tiny (raw c v) d) := by
  funext z
  unfold Mark.datum value
  rw [ite_eq_right (show (tiny (raw c v) d).1 ≠ 0 from hn)]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Survey.Regularity
end
