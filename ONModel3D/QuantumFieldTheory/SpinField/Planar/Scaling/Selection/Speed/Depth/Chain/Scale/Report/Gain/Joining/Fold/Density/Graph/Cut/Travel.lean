module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Cut.Group

/-! An entire chain may enclose the same insertion. The consecutive
changes of root then cancel, leaving only the two end readings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Seam

open Finset Cut Network Diagram Diagram.Forest WordJet
open Cut.Scheme (merge)
open Cut.Wall (packet)
open scoped Classical

variable {α β κ : Type} [Fintype κ] (u v : Slot α β → Direction)

theorem travel_packet (W : ℕ → Wall α β κ) (n : ℕ) (A P : Program α β) :
    ∑ l ∈ range n, change u v (W l) (exterior W n (l+1) A) (packet W P l) true =
      root u v ((exterior W n 0 A).mul P) - root u v (A.mul (packet W P n)) := by
  induction n generalizing A with
  | zero => rw [sum_range_zero,exterior,packet,sub_self]
  | succ n ih =>
    have h : (∑ l ∈ range n, change u v (W l) (exterior W (n+1) (l+1) A) (packet W P l) true) =
        ∑ l ∈ range n, change u v (W l) (exterior W n (l+1) ((turn (W n)).erase A))
          (packet W P l) true := by
      refine sum_congr rfl fun l hl => ?_
      rw [exterior_step _ _ _ _ (mem_range.mp hl)]
    rw [sum_range_succ,h,ih,exterior_top,exterior_step _ _ _ _ (Nat.zero_le _),
      change,ite_eq_left (rfl : true = true),packet,root_comm u v (packet W P n),sub_add_sub_cancel]

variable {s : Shape} (S : Scheme s α β κ) (a b : ℝ) (x : Data s) (E : Branch s → Program α β)

def opened (p : Option (Branch s)) :=
  (behind S E p).mul (merge (children a b x univ p) (S.branch a b x))

def jump (C : Branch s → Prop) : Branch s → Direction
  | .inl _ => 0
  | .inr i => ∑ l ∈ range (s.2.2 i+1), change u v (S.wall i l)
      (upper S E i l) (lower S a b x i l) (decide (C (.inr i)))

variable {S a b x E}

theorem Routed.jump (h : Routed S a b x E) (ha : 1 < a) (hb : a^2 < b)
    (C : Branch s → Prop) (h₀ : ∀ j, ¬ C (.inl j))
    {p : Option (Branch s)} {i : Branch s} (hi : i ∈ children a b x univ p) :
    Seam.jump u v S a b x E C i =
      if C i then root u v (opened S a b x E (some i)) - root u v (opened S a b x E p)
      else 0 := by
  cases i with
  | inl j => rw [Seam.jump,ite_eq_right (h₀ j)]
  | inr i =>
    have hp : root u v (opened S a b x E p) =
        root u v ((E (.inr i)).mul (S.branch a b x (.inr i))) := by
      rw [opened,root_merge _ _ _ _ _ hi,← h p _ hi]
    by_cases hc : C (.inr i)
    · rw [hp,congrFun (S.branch_eq ha hb x) (.inr i),Scheme.step,ite_eq_left hc,Seam.jump]
      simp only [decide_eq_true hc,upper,lower]
      exact travel_packet ..
    simp [Seam.jump,hc,change]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Seam
end
