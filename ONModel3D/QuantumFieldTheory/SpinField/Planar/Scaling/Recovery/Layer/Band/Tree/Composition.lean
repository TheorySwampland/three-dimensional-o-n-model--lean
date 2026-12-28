module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Band.Tree.Full

/-! Chapman–Kolmogorov identity on nested input windows. First
sample the intermediate box as a whole, then sample the final word
from those letters. This is the same kernel as the merged private rule. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Band.Tree

open UniqueCFT.Report (Law)
open Letter (Word)

variable {A H B : Type} [Fintype A] [Fintype B] {N m r : ℕ}
    (K : Site → Word H r → Law A) (T : Site → Word A m → Law B)

theorem transition_merge (w : Site → H) :
    transition (N := N) (merge K T) ((box (combine N (combine m r))).restrict w) =
      (transition (N := combine N m) K ((box (combine (combine N m) r)).restrict w)).bind
        (transition (N := N) T) := by
  let W (i : ↥(box N)) (d : ↥(box m)) (e : ↥(box r)) :=
    w (child (combine m r) i.val (grid m r (d,e)))
  let V (i : ↥(box N)) := Law.array fun d => K (child m i.val d) (W i d)
  have he (v : Word A (combine N m)) :
      (Law.array V).mass (group A N m v) =
        (transition (N := combine N m) K ((box (combine (combine N m) r)).restrict w)).mass v := by
    have h := Fintype.prod_equiv (grid N m)
      (fun p => (K (child m p.1.val p.2) (W p.1 p.2)).mass (v (grid N m p)))
      (fun j => (K j.val (fun e => w (child r j.val e))).mass (v j))
      (fun p => by
        have hW : W p.1 p.2 = fun e => w (child r (child m p.1.val p.2) e) :=
          funext fun e => congrArg w (child_child p.1.val p.2 e).symm
        rw [hW]
        rfl)
    rw [Fintype.prod_prod_type] at h
    exact h
  change Law.array (fun i => (V i).bind (T i.val)) = _
  rw [← Law.array_bind V (fun i => T i.val)]
  ext b
  refine (Fintype.sum_equiv (group A N m) _ _ fun v => ?_).symm
  exact congrArg (· * (transition T v).mass b) (he v).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Band.Tree
end
