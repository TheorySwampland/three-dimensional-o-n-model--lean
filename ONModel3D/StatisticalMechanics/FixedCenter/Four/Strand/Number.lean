module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Strand.Definition

/-! Uniformity across the numbered copies of an edge in the half-tilted
orientation sum. This converts the fixed-merge comparison into the square
of the net-flow numerator divided by the number of copies. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Strand

open PhaseDiagram Finset
open Five.Angular (Flow atom Z)
open Arrow (total net law avg mean slope scale cov part joint)
open Merge (charge flux half Orientation)

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] {u v : E → V}
  {J t : E → ℝ} {k c : E} {n : E → ℕ}

open XY.Current.Label (sign)
open scoped Classical

def coefficient (u v : E → V) (t : E → ℝ) (n : E → ℕ) (e : E) (j : Fin (n e)) : ℝ :=
  ∑ x : Orientation n, half u v t x * sign (x e j)

def current (u v : E → V) (t : E → ℝ) (n : E → ℕ) (e : E) : ℝ :=
  ∑ x : Orientation n, half u v t x * flux x e

def renumber (σ : ∀ e, Equiv.Perm (Fin (n e))) : Equiv.Perm (Orientation n) where
  toFun x e j := x e (σ e j)
  invFun x e j := x e ((σ e).symm j)
  left_inv x := funext fun _ => funext fun _ => by simp
  right_inv x := funext fun _ => funext fun _ => by simp

omit [Fintype E] in
theorem flux_renumber (σ : ∀ e, Equiv.Perm (Fin (n e))) (x : Orientation n) :
    flux (renumber σ x) = flux x :=
  funext fun e => Equiv.sum_comp (σ e) (fun j => sign (x e j))

omit [Fintype V] [DecidableEq V] in
theorem coefficient_eq (u v : E → V) (t : E → ℝ) (e : E) (i j : Fin (n e)) :
    coefficient u v t n e i = coefficient u v t n e j := by
  let σ : ∀ a, Equiv.Perm (Fin (n a)) :=
    Function.update (fun _ => Equiv.refl _) e (Equiv.swap i j)
  refine Fintype.sum_equiv (renumber σ) _ _ fun x => ?_
  have he : renumber σ x e j = x e i := by
    change x e (σ e j) = x e i
    rw [show σ e = Equiv.swap i j from Function.update_self _ _ _, Equiv.swap_apply_right]
  rw [he, half, half, flux_renumber]

omit [Fintype V] [DecidableEq V] in
theorem sum_coefficient (u v : E → V) (t : E → ℝ) (n : E → ℕ) (e : E) :
    ∑ j, coefficient u v t n e j = current u v t n e := by
  unfold coefficient current flux
  simp only [Int.cast_sum, mul_sum]
  rw [sum_comm]

omit [Fintype V] [DecidableEq V] in
theorem coefficient_mul (u v : E → V) (t : E → ℝ) (e : E) (i : Fin (n e)) :
    (n e : ℝ) * coefficient u v t n e i = current u v t n e := by
  rw [← sum_coefficient]
  have h : ∑ _j : Fin (n e), coefficient u v t n e i = ∑ j, coefficient u v t n e j :=
    sum_congr rfl fun j _ => coefficient_eq _ _ _ _ i j
  simpa only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] using h

omit [Fintype V] [DecidableEq V] in
theorem sum_coefficient_sq (u v : E → V) (t : E → ℝ) (n : E → ℕ) (e : E) :
    (n e : ℝ) * ∑ j, coefficient u v t n e j ^ 2 = current u v t n e ^ 2 := by
  calc
    _ = ∑ j, current u v t n e * coefficient u v t n e j := by
      rw [mul_sum]
      exact sum_congr rfl fun j _ => by rw [sq, ← mul_assoc, coefficient_mul]
    _ = _ := by rw [← mul_sum, sum_coefficient, sq]

omit [DecidableEq V] in
theorem part_mul (u v : E → V) (J t : E → ℝ) (n : E → ℕ) (e : E) :
    (n e : ℝ) * part u v J t n e =
      Merge.intensity J n * current u v t n e ^ 2 / (Z u v J t 1 * Z u v J 0 1) := by
  rw [part, Merge.mergedDiff_eq, ← mul_div_assoc, mul_left_comm]
  exact congrArg (fun x => Merge.intensity J n * x / _) (sum_coefficient_sq u v t n e)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Strand
end
