module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Space.Rect
import Mathlib.Data.Fin.Rev

/-! Reversing either physical coordinate preserves the rectangular
bulk. The corresponding pair of faces exchanges its two endpoints. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Heat.Board.Space

open Double Finset

variable {n m : ℕ} {w h W H : ℕ+}

def Oriented (s : Bool) (e : Fin w.val ≃ Fin W.val) : Prop :=
  ∀ i, (e i).val = (if s then i.rev else i).val

variable {s r : Bool} {e : Fin w.val ≃ Fin W.val} {f : Fin h.val ≃ Fin H.val}

private theorem Oriented.spec (he : Oriented s e) :
    ∃ hw : w = W, e = (if s then Fin.revPerm else Equiv.refl _).trans
      (finCongr (congrArg (fun d : ℕ+ => d.val) hw)) := by
  have hw : w = W := by simpa using Fintype.card_congr e
  subst W
  refine ⟨rfl,Equiv.ext fun i => Fin.ext ?_⟩
  cases s <;> exact he i

theorem Oriented.endpoint (he : Oriented s e) (t : Bool) :
    e (Space.endpoint w t) = Space.endpoint W (Bool.xor s t) := by
  obtain ⟨rfl,rfl⟩ := he.spec
  cases s <;> cases t <;> simp [Space.endpoint]

theorem Oriented.inside (he : Oriented s e) (x : Line n m W) :
    Space.inside (fun i => x (e i)) = Space.inside x := by
  obtain ⟨rfl,rfl⟩ := he.spec
  cases s
  · rfl
  · exact inside_reverse x

theorem Oriented.body [NeZero m] (he : Oriented s e) (hf : Oriented r f) (x : Rect n m W H) :
    Space.body (fun i j => x (e i) (f j)) = Space.body x := by
  unfold Space.body
  refine congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ ?_) ?_
  · refine Eq.trans ?_ (e.prod_comp (fun i => ∏ j, siteWeight (x i j)))
    exact Finset.prod_congr rfl fun i _ => f.prod_comp (fun j => siteWeight (x (e i) j))
  · refine Eq.trans ?_ (f.prod_comp (fun j => Space.inside (fun i => x i j)))
    exact Finset.prod_congr rfl fun j _ => he.inside (fun i => x i (f j))
  · refine Eq.trans ?_ (e.prod_comp (fun i => Space.inside (x i)))
    exact Finset.prod_congr rfl fun i _ => hf.inside (x (e i))

theorem Oriented.horizontal (hf : Oriented r f) (e : Fin w.val ≃ Fin W.val) (x : Rect n m W H)
    (t : Bool) :
    Space.horizontal (fun i j => x (e i) (f j)) t =
      (fun i => Space.horizontal x (Bool.xor r t) (e i)) := by
  exact funext fun i => congrArg (x (e i)) (hf.endpoint t)

theorem Oriented.vertical (he : Oriented s e) (f : Fin h.val ≃ Fin H.val) (x : Rect n m W H)
    (t : Bool) :
    Space.vertical (fun i j => x (e i) (f j)) t =
      (fun j => Space.vertical x (Bool.xor s t) (f j)) := by
  simp only [Space.vertical,he.endpoint]

theorem idle_comp (e : Fin w.val ≃ Fin W.val) (x : Line n m W) :
    idle (fun i => x (e i)) = idle x :=
  e.prod_comp (fun i => port (fun _ => none) (x i))

theorem join_comp (e : Fin w.val ≃ Fin W.val) (x y : Line n m W) :
    Space.join (fun i => x (e i)) (fun i => y (e i)) = Space.join x y :=
  e.prod_comp (fun i => across (x i) (y i))

theorem cover_comp (e : Fin w.val ≃ Fin W.val) (p : Label n m W) (x : Line n m W) :
    cover (fun i => p (e i)) (fun i => x (e i)) = cover p x :=
  e.prod_comp (fun i => port (p i) (x i))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Heat.Board.Space
end
