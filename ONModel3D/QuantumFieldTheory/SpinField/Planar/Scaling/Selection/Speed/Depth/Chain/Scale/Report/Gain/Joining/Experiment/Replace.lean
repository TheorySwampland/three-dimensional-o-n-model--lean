module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Pullback

/-! Apply the finite corrections above the priced cut in the restart as
well. The sensor comparison uses only the unchanged lower rows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment


open Finset MeasureTheory Reference
open Recovery.Letter (Sensor Word)
open Recovery.Layer.Band.Tree (child combine iterate iterate_read push)
open UniqueCFT.Report (Law)
open StatisticalMechanics
open LayerBridge.Exterior (read)
open scoped Classical

variable {B : Type} [Fintype B] [Nonempty B]
    {m i k ℓ : ℕ} {L R : Layout m} {H : Word B m → Law B}
    {r : Rows L B} {v : Rows R B} {z : Site} {P : Sensor B 0 ℓ}

namespace Rows

def replace (v : Rows R B) (k : ℕ) (K : ℕ → Site → Word B m → Law B) : Rows R B :=
  {v with rule := fun i => if i ≤ k then v.rule i else K (i-(k+1))}

omit [Nonempty B] in
theorem replace_rule (v : Rows R B) (K : ℕ → Site → Word B m → Law B) (i : ℕ) :
    (v.replace k K).rule (k+1+i) = K i := by
  change (if k+1+i ≤ k then _ else K (k+1+i-(k+1))) = _
  rw [ite_eq_right (by omega : ¬k+1+i ≤ k),Nat.add_sub_cancel_left]

theorem replace_output (v : Rows R B) (K : ℕ → Site → Word B m → Law B)
    (hi : i ≤ k) (η : Pattern 2 R.region) (z : Site) :
    (v.replace k K).output H η i z = v.output H η i z := by
  induction i generalizing z with
  | zero => rfl
  | succ i ih =>
    have hj := Nat.le_of_succ_le hi
    have he : (v.replace k K).rule i = v.rule i := ite_eq_left hj
    rw [output,output,he]
    simp only [ih hj]

end Rows

def Restart.replace (a : Restart r H) (w : Rows L B) (hw : w.sensor = r.sensor) :
    Restart w H where
  depth := a.depth
  layout := a.layout
  rows := a.rows.replace a.depth w.rule
  embedding := a.embedding
  separate := a.separate
  copies := by
    refine ⟨?_,fun i z _ => congrFun (Rows.replace_rule _ _ i) z⟩
    intro z hz
    have he : (a.rows.replace a.depth w.rule).rule a.depth =
        a.rows.rule a.depth := ite_eq_left le_rfl
    rw [he]
    exact a.copies.original z hz
  agrees σ z d := by
    rw [hw,Rows.replace_output _ _ le_rfl]
    exact a.agrees σ z d

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
