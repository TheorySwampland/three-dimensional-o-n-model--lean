module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Localized.Shift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Replace a first difference by the difference over a full stride. The remaining factor has no kernel on any band with strictly positive rates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed.Localized

open Filter Finset Module
open scoped Topology Classical


variable {E : Type*} [AddCommGroup E] [Module ℝ E]

def roll (c : ℝ) (x : ℕ → E) : ℕ → ℕ → E
  | 0, _ => 0
  | d+1, n => x (n+d) + c • roll c x d n

theorem roll_diff (c : ℝ) (x : ℕ → E) (d n : ℕ) :
    roll c (diff c x) d n = x (n+d) - c^d • x n := by
  induction d with
  | zero => simp [roll]
  | succ d ih =>
    rw [roll,diff,ih,smul_sub,smul_smul,pow_succ',Nat.add_succ n d]
    abel

theorem diff_roll (a c : ℝ) (x : ℕ → E) (d : ℕ) :
    diff a (roll c x d) = roll c (diff a x) d := by
  funext n
  induction d with
  | zero => simp [diff,roll]
  | succ d ih =>
    rw [diff] at ih
    rw [diff,roll,roll,roll,diff,Nat.add_right_comm n 1 d,← ih]
    simp only [smul_sub,smul_add,smul_smul,mul_comm c a]
    abel

theorem kill_roll (l : List ℝ) (c : ℝ) (x : ℕ → E) (d : ℕ) :
    kill l (roll c x d) = roll c (kill l x) d := by
  induction l generalizing x with
  | nil => rfl
  | cons a l ih => rw [kill,diff_roll,ih,kill]

theorem roll_zero (c : ℝ) (d : ℕ) : roll c (0 : ℕ → E) d = 0 := by
  induction d with
  | zero => rfl
  | succ d ih =>
    funext n
    rw [roll,ih,Pi.zero_apply,Pi.zero_apply,smul_zero,zero_add]

theorem geometric {a : ℝ} {x : ℕ → E} (h : diff a x = 0) (d n : ℕ) :
    x (n+d) = a^d • x n := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hs : x (n+d+1) = a • x (n+d) := sub_eq_zero.mp (congrFun h (n+d))
    rw [Nat.add_succ,hs,ih,smul_smul,pow_succ']

theorem roll_geometric {a c : ℝ} {x : ℕ → E} (h : diff a x = 0)
    (ha : 0 < a) (hc : 0 < c) (d : ℕ) :
    ∃ b ≥ (0:ℝ), (0 < d → 0 < b) ∧ roll c x d = b • x := by
  induction d with
  | zero => exact ⟨0,le_rfl,fun hd => (lt_irrefl _ hd).elim,(zero_smul ℝ x).symm⟩
  | succ d ih =>
    obtain ⟨b,hb,_,he⟩ := ih
    refine ⟨a^d+c*b,by positivity,fun _ => by positivity,?_⟩
    funext n
    rw [roll,geometric h,he,Pi.smul_apply,Pi.smul_apply,smul_smul,add_smul]

theorem roll_injective {l : List ℝ} {x : ℕ → E} {c : ℝ} {d : ℕ}
    (h : kill l x = 0) (hl : ∀ a ∈ l, 0 < a) (hc : 0 < c) (hd : 0 < d)
    (hx : roll c x d = 0) : x = 0 := by
  induction l generalizing x with
  | nil => exact h
  | cons a l ih =>
    have he : diff a x = 0 := ih h (fun r hr => hl r (List.mem_cons_of_mem _ hr)) (by
      rw [← diff_roll,hx]
      funext n
      simp [diff])
    obtain ⟨b,_,hb,hb'⟩ := roll_geometric he (hl a (List.mem_cons_self ..)) hc d
    exact (smul_eq_zero.mp (hb'.symm.trans hx)).resolve_left (hb hd).ne'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed.Localized
end
