module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Axis.Line
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Power.Interpolation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Posterior.Ray
import Mathlib.Tactic.Ring

/-! A separate variable records each input degree. The weighted degree
counts the power after restricting to a polynomial curve. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Interpolation

open Filter Finset Module Reference Reference.Action Reference.Action.Series MvPowerSeries
open Reference.Substitution (mon)
open Axis (pull line line_zero terms mem_terms term_pull monomial_line)
open scoped Classical Topology

variable {n m k : ℕ} {E : Type} [AddCommGroup E] [Module ℝ E]


def mass (d : Fin (n+1) →₀ ℕ) := ∑ i, (i.val+1) * d i

def path (n : ℕ) (i : Fin (n+1)) : MvPowerSeries Unit ℝ := X () ^ (i.val+1)

def lower (n : ℕ) (t : ℝ) (i : Fin (n+1)) := if i = Fin.last n then 0 else t^(i.val+1)

def top (n : ℕ) : Fin (n+1) → ℝ := Pi.single (Fin.last n) 1

theorem path_zero (i : Fin (n+1)) : constantCoeff (path n i) = 0 := by
  simp [path]

theorem mass_single (i : Fin (n+1)) :
    mass (Finsupp.single i 1) = i.val+1 := by
  simp [mass,Finsupp.single_apply]

theorem mass_bounds (d : Fin (n+1) →₀ ℕ) :
    d.degree ≤ mass d ∧ mass d ≤ (n+1) * d.degree := by
  rw [Finsupp.degree_eq_sum,mass,Finset.mul_sum]
  exact ⟨sum_le_sum fun i _ => Nat.le_mul_of_pos_left _ (Nat.succ_pos _),
    sum_le_sum fun i _ => Nat.mul_le_mul_right _ i.isLt⟩

theorem mass_low {d : Fin (n+1) →₀ ℕ} (hm : mass d = n+1) (hd : 2 ≤ d.degree) :
    d (Fin.last n) = 0 := by
  have he : mass d = (∑ i, i.val * d i) + d.degree := by
    simp only [mass,Finsupp.degree_eq_sum,add_mul,one_mul,sum_add_distrib]
  by_contra hn
  have hh := Finset.single_le_sum (f := fun i => i.val * d i)
    (fun _ _ => Nat.zero_le _) (mem_univ (Fin.last n))
  rw [Fin.val_last] at hh
  have hu := Nat.le_mul_of_pos_right n (Nat.pos_of_ne_zero hn)
  omega

theorem path_term (d : Fin (n+1) →₀ ℕ) :
    d.prod (fun i j => path n i ^ j) = X () ^ mass d := by
  rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp only [path,← pow_mul,Finset.prod_pow_eq_pow_sum,mass]

theorem lower_term (d : Fin (n+1) →₀ ℕ) (t : ℝ) :
    mon d (lower n t) = if d (Fin.last n) = 0 then t^mass d else 0 := by
  unfold mon
  split
  · rename_i hm
    rw [mass,← Finset.prod_pow_eq_pow_sum]
    refine prod_congr rfl fun i _ => ?_
    by_cases hi : i = Fin.last n
    · simp [hi,hm]
    rw [lower,ite_eq_right hi,pow_mul]
  rename_i hm
  exact prod_eq_zero (mem_univ (Fin.last n)) (by simp [lower,hm])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Interpolation
end
