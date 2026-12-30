module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Direction.Taylor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Direction.Product

/-! The word applied to an analytic reading is its ordered Taylor
expansion in the words of the identity. This holds before taking any
size estimate or assuming that the directions commute. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Direction

open Filter Strip Selection.Scale
open scoped Topology

variable {ι X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (d : Direction ι X) {n m : ℕ} {f : X → Y}

def stateWord (n : ℕ) : FieldWord ι X := fun _ w => d.read n id (List.ofFn w)

private theorem pick_center (n : ℕ) (w : Fin (m+1) → ι) {j : Fin (m+1)} (s : Block j) :
    d.read n (fun x => x - d.point n) (pick w s.val) = d.stateWord n _ (chosen s w) := by
  have h : pick w s.val = List.ofFn (chosen s w) :=
    pick_of_card w (Finset.mem_powersetCard.mp s.property).2
  rw [h,stateWord,List.ofFn_succ]
  exact d.read_sub_const (f := id) _ _ _

private theorem pick_rest (w : Fin (m+1) → ι) {j : Fin (m+1)} (s : Block j) :
    pick w s.valᶜ = List.ofFn (rest s w) := by
  have h : (s.valᶜ).card = m-j.val := by
    rw [Finset.card_compl,Fintype.card_fin,(Finset.mem_powersetCard.mp s.property).2,
      Nat.succ_sub_succ_eq_sub]
  exact pick_of_card w h

variable [CompleteSpace X] [CompleteSpace Y]

theorem read_expand (hf : AnalyticAt ℝ f (d.point n)) (w : Fin m → ι) :
    d.read n f (List.ofFn w) = expand (d.stateWord n) m w (tensor f (d.point n)) := by
  induction m using Nat.strong_induction_on generalizing f with
  | ind m ih =>
    cases m with
    | zero => simp [read,expand,tensor]
    | succ m =>
      obtain ⟨H,hH,he,hT⟩ := difference hf
      let z := fun x => x - d.point n
      have hz : AnalyticAt ℝ z (d.point n) := analyticAt_id.sub analyticAt_const
      have hd : d.read n f (List.ofFn w) =
          d.read n (fun x => H x (z x)) (List.ofFn w) := by
        rw [d.read_congr he,List.ofFn_succ,d.read_const_add]
      rw [hd,d.read_apply hH hz w,sum_blocks _ (by simp [pick,read,z]),expand]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun s _ => ?_
      have ha (a : X) : AnalyticAt ℝ (fun x => H x a) (d.point n) :=
        ((ContinuousLinearMap.apply ℝ Y a).analyticAt _).comp hH
      rw [pick_rest w s,show d.read n z (pick w s.val) = _ from d.pick_center n w s,
        ← d.read_eval hH,ih (m-j.val) (by omega) (ha _) (rest s w)]
      exact congrArg (expand (d.stateWord n) _ (rest s w)) (funext (hT _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Direction
end
