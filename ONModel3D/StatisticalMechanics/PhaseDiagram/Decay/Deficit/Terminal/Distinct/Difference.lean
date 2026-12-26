module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Distinct.Evaluate
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Distinct

/-! Common normal differences of a position table, slow/translate.md (2)–(4). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Distinct

open Finset fwdDiff Mirror

variable {J : Type} {I : Type}

/-- All positions move together by an even number of normal steps. -/
def advance (n : ℕ) (x : J → Site) : J → Site := fun a => slide (2*(n:ℤ)) (x a)

theorem advance_zero (x : J → Site) : advance 0 x = x := by
  funext a
  simp [advance,slide_zero]

theorem advance_add (n m : ℕ) (x : J → Site) : advance n (advance m x) = advance (n+m) x := by
  funext a
  rw [advance,advance,slide_slide,advance,Nat.cast_add,mul_add,add_comm]

theorem advance_injective (n : ℕ) : Function.Injective (advance (J := J) n) := by
  intro x y h
  funext a
  exact slide_inj (2*(n:ℤ)) (congrFun h a)

/-- Discrete differences in the common normal coordinate. -/
def diff (b : ℕ) (F : (J → Site) → ℝ) (x : J → Site) : ℝ :=
  (fwdDiff 1)^[b] (fun n => F (advance n x)) 0

theorem diff_zero (F : (J → Site) → ℝ) : diff 0 F = F := by
  funext x
  simp [diff,advance_zero]

theorem diff_value (b : ℕ) (F : (J → Site) → ℝ) (x : J → Site) (l : ℕ) :
    (fwdDiff 1)^[b] (fun n => F (advance n x)) l = diff b F (advance l x) := by
  simp only [diff,advance_add]
  exact (by simpa only [zero_add] using (fwdDiff_iter_comp_add (1:ℕ)
    (fun n => F (advance n x)) l b 0).symm)

theorem diff_move (b l : ℕ) (F : (J → Site) → ℝ) (x : J → Site) :
    diff b (fun y => F (advance l y)) x = diff b F (advance l x) := by
  simp only [diff,advance_add,add_comm l]

theorem diff_succ (b : ℕ) (F : (J → Site) → ℝ) (x : J → Site) :
    diff (b+1) F x = diff b F (advance 1 x) - diff b F x := by
  rw [diff,Function.iterate_succ_apply',fwdDiff,zero_add,diff_value,diff_value,advance_zero]

theorem diff_first (b : ℕ) (F : (J → Site) → ℝ) :
    diff (b+1) F = diff b (fun x => F (advance 1 x) - F x) := by
  funext x
  rw [diff,Function.iterate_succ_apply,diff]
  simp only [advance_add,add_comm 1]
  rfl

theorem diff_sum (b : ℕ) (s : Finset I) (f : I → (J → Site) → ℝ) :
    diff b (fun x => ∑ i ∈ s, f i x) = fun x => ∑ i ∈ s, diff b (f i) x := by
  induction b with
  | zero => simp only [diff_zero]
  | succ b ih =>
    funext x
    simp only [diff_succ,ih,sum_sub_distrib]

theorem diff_neg (b : ℕ) (F : (J → Site) → ℝ) :
    diff b (fun x => -F x) = fun x => -diff b F x := by
  induction b with
  | zero => simp only [diff_zero]
  | succ b ih =>
    funext x
    simp only [diff_succ,ih]
    ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Distinct
end
