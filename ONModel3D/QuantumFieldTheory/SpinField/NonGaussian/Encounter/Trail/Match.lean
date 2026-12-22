module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Encounter.Trail.Full

/-! Resolve the first labelled pairing, leaving all other open ends
unmatched. With several identical terminal sites this counts their
distinct labels, including all permutations of four labels at a cut. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Encounter.Trail

open Bridge.Orientation Bridge.Loop
open Dipole.Label (cut cut_cons cut_nil)

variable {I : Type}
local notation "B" => List (I × I)

theorem cut_add (N : List I) (F G : I → List I → ℝ) :
    cut N (fun a Q => F a Q + G a Q) = cut N F + cut N G := by
  induction N generalizing F G with
  | nil => simp
  | cons b N ih =>
    simp only [cut_cons, ih]
    ring

theorem cut_nonneg {N : List I} {F : I → List I → ℝ} (h : ∀ b Q, 0 ≤ F b Q) :
    0 ≤ cut N F := by
  induction N generalizing F with
  | nil => exact le_rfl
  | cons b N ih => exact add_nonneg (h b N) (ih fun _ _ => h _ _)

private theorem cut_repeat (b : I) (k : ℕ) (F : I → List I → ℝ) :
    cut (List.replicate (k+1) b) F = ((k:ℝ)+1) * F b (List.replicate k b) := by
  induction k generalizing F with
  | zero => simp [List.replicate_succ,cut_cons]
  | succ k ih =>
    rw [List.replicate_succ,cut_cons,ih,← List.replicate_succ,Nat.cast_add,Nat.cast_one]
    ring

variable [DecidableEq I]

private theorem depart_cut (a : I) (l : B) (N : List I)
    (F : I → B → I → List I → ℝ) :
    depart a l (fun x w => cut N (F x w)) =
      cut N (fun b Q => depart a l (fun x w => F x w b Q)) := by
  induction N generalizing F with
  | nil => simp [depart_zero]
  | cons b N ih => simp only [cut_cons,Bridge.Loop.depart_plus,ih]

variable [Fintype I]

theorem matching (a : I) (P N : List I) (l : B) :
    full (a::P) N l = cut N (fun b Q => link a b (full P Q) l) := by
  induction l using (measure (fun w : B => w.length)).wf.induction generalizing a with
  | h l ih =>
    rw [full_step, depart_congr (f := fun x w => full (x::P) N w) a l
      (fun x w hw => ih w hw x), depart_cut]
    conv_rhs => simp only [link_step a,cut_add,cut_mul]

theorem link_le (a b : I) (P N : List I) :
    link a b (full P N) ≤ full (a::P) (b::N) := by
  intro l
  rw [matching, cut_cons]
  exact le_add_of_nonneg_right (cut_nonneg fun x Q => link_nonneg _ _ (full_nonneg _ _) _)

theorem identical (a b : I) (P : List I) :
    full (a::P) (List.replicate (P.length+1) b) = fun l =>
      ((P.length:ℝ)+1) * link a b (full P (List.replicate P.length b)) l := by
  funext l
  rw [matching, cut_repeat]

theorem singleton (a b : I) : full [a] [b] = link a b vac := by
  funext l
  rw [matching, cut_cons, cut_nil, add_zero]
  exact congrArg (fun f => link a b f l) (funext full_nil)

theorem two (a b c d : I) (l : B) :
    full [a,b] [c,d] l = link a c (link b d vac) l + link a d (link b c vac) l := by
  rw [matching, cut_cons, cut_cons, cut_nil, add_zero, singleton, singleton]

theorem four_to_one (a b c d x : I) (l : B) :
    full [a,b,c,d] [x,x,x,x] l =
      24 * link a x (link b x (link c x (link d x vac))) l := by
  have h₁ := identical a x [b,c,d]
  have h₂ := identical b x [c,d]
  have h₃ := identical c x [d]
  norm_num [List.replicate_succ, singleton] at h₁ h₂ h₃
  rw [h₁,h₂,h₃,link_mul,link_mul,link_mul]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Encounter.Trail
