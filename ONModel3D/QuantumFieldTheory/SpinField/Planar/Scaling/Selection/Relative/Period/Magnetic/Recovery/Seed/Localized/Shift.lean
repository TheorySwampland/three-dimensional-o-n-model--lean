module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! An ordered list of real roots specifies an annihilator in the forward shift. Multiplicities remain explicit, and all identities commute with real linear tests. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed.Localized

open Filter Finset Module
open scoped Topology Classical


variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

def diff (c : ℝ) (x : ℕ → E) (n : ℕ) := x (n+1) - c • x n

def kill : List ℝ → (ℕ → E) → (ℕ → E)
  | [], x => x
  | c :: l, x => kill l (diff c x)

theorem kill_append (l t : List ℝ) (x : ℕ → E) :
    kill (l ++ t) x = kill t (kill l x) := by
  induction l generalizing x with
  | nil => rfl
  | cons c l ih => exact ih (diff c x)

theorem diff_comm (a c : ℝ) (x : ℕ → E) :
    diff a (diff c x) = diff c (diff a x) := by
  funext n
  simp only [diff,smul_sub,smul_smul,mul_comm a c]
  abel

theorem kill_diff (l : List ℝ) (c : ℝ) (x : ℕ → E) :
    kill l (diff c x) = diff c (kill l x) := by
  induction l generalizing x with
  | nil => rfl
  | cons a l ih => rw [kill,kill,diff_comm a c,ih]

theorem kill_zero (l : List ℝ) : kill l (0 : ℕ → E) = 0 := by
  induction l with
  | nil => rfl
  | cons c l ih =>
    rw [kill,kill_diff,ih]
    funext n
    simp [diff]

theorem kill_map (l : List ℝ) (L : E →ₗ[ℝ] F) (x : ℕ → E) :
    kill l (fun n => L (x n)) = fun n => L (kill l x n) := by
  induction l generalizing x with
  | nil => rfl
  | cons c l ih =>
    have e : diff c (fun n => L (x n)) = fun n => L (diff c x n) := by
      funext n
      rw [diff,diff,map_sub,map_smul]
    rw [kill,e,ih]
    rfl

theorem kill_sub (l : List ℝ) (x y : ℕ → E) :
    kill l (x-y) = kill l x - kill l y := by
  induction l generalizing x y with
  | nil => rfl
  | cons c l ih =>
    have e : diff c (x-y) = diff c x - diff c y := by
      funext n
      simp only [diff,Pi.sub_apply,smul_sub]
      abel
    rw [kill,e,ih]
    rfl

theorem kill_smul (l : List ℝ) (a : ℝ) (x : ℕ → E) :
    kill l (a • x) = a • kill l x :=
  kill_map l (a • (LinearMap.id : Module.End ℝ E)) x

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed.Localized
end
