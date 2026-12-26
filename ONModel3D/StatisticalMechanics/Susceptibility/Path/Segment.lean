module

public import ONModel3D.StatisticalMechanics.Susceptibility.Path.Chain

/-! Projection to fewer counts and cutting a walk at a marked step.
The resulting two walks both include their terminal vertex. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Path.Chain

open scoped ENNReal
open Weight

variable {V D M K : Type} [AddCommMonoid M] [AddCommMonoid K] [DecidableEq V]
  [Fintype D] (C : Chain V D M)

theorem kernel_along (B : Chain V D K) (π : M →+ K) (hs : C.s = B.s) (ht : C.t = B.t)
    (hb : ∀ x, π (C.base x) = B.base x) (he : ∀ d, along π (C.edge d) = B.edge d)
    (x y : V) : along π (C.kernel x y) = B.kernel x y := by
  let U (z : V) : Weight K := if z = y then 1 else 0
  apply congrFun (f := fun z => along π (C.kernel z y)) (g := fun z => B.kernel z y)
  refine B.unique (U := U) ?_ (fun z => B.kernel_eq z y)
  intro z
  rw [C.kernel_eq z y]
  simp only [site, map_mul, along_scalar, along_point, hb, map_add, apply_ite (along π),
    map_one, map_zero, next, map_sum, hs, ht, he, U]

variable [DecidableEq D] [Fintype V] (ν : M →+ ℝ≥0∞)

omit [Fintype V] in
theorem mark_next (d : D)
    (he : ∀ e, mark ν (C.edge e) = if e = d then C.edge e else 0)
    (x : V) (F : V → Weight M) :
    mark ν (C.next x F) = (if C.s d = x then C.edge d * F (C.t d) else 0) +
      C.next x (fun y => mark ν (F y)) := by
  rw [next, map_sum]
  have h (e : D) :
      mark ν (if C.s e = x then C.edge e * F (C.t e) else 0) =
        (if e = d then (if C.s d = x then C.edge d * F (C.t d) else 0) else 0) +
        if C.s e = x then C.edge e * mark ν (F (C.t e)) else 0 := by
    by_cases hd : e = d
    · subst e
      by_cases hx : C.s d = x <;> simp [hx, mark_mul, he]
    · by_cases hx : C.s e = x <;> simp [hd, hx, mark_mul, he]
  simp only [h, Finset.sum_add_distrib, next]
  simp

theorem kernel_mark (d : D) (hb : ∀ x, ν (C.base x) = 0)
    (he : ∀ e, mark ν (C.edge e) = if e = d then C.edge e else 0)
    (x y : V) :
    mark ν (C.kernel x y) = C.kernel x (C.s d) * C.edge d * C.kernel (C.t d) y := by
  let U (z : V) : Weight M := if C.s d = z then C.edge d * C.kernel (C.t d) y else 0
  have h (z : V) : mark ν (C.kernel z y) = C.site z *
      (U z + C.next z (fun w => mark ν (C.kernel w y))) := by
    rw [C.kernel_eq z y, mark_mul, map_add, C.mark_next ν d he]
    have hsite : mark ν (C.site z) = 0 := by simp [site, mark_mul, hb]
    have hi : mark ν (if z = y then 1 else 0) = 0 := by split_ifs <;> simp
    rw [hsite, zero_mul, zero_add, hi, zero_add]
  rw [C.solve (U := U) (F := fun z => mark ν (C.kernel z y)) h x]
  simp [U, mul_assoc]

omit [DecidableEq D] [Fintype V] in
/-- The same walks enumerated from the last step. -/
theorem exactLength_last (n : ℕ) (x y : V) :
    C.exactLength y (n + 1) x =
      (∑ d, C.exactLength (C.s d) n x * (if C.t d = y then C.edge d else 0)) * C.site y := by
  induction n generalizing x y with
  | zero =>
    rw [exactLength, next, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun d _ => ?_
    by_cases hx : C.s d = x
    · by_cases hy : C.t d = y
      · simp [exactLength, hx, hy, mul_assoc]
      · simp [exactLength, hx, hy]
    · simp [exactLength, hx, Ne.symm hx]
  | succ n ih =>
    have h (m : ℕ) (a b : V) : C.exactLength b (m + 1) a =
        C.site a * ∑ d, (if C.s d = a then C.edge d else 0) * C.exactLength b m (C.t d) := by
      simp only [exactLength, next, ite_mul, zero_mul]
    rw [h (n + 1)]
    conv_lhs =>
      arg 2
      arg 2
      ext d
      rw [ih]
    conv_rhs =>
      arg 1
      arg 2
      ext d
      rw [h n]
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun e _ => ?_
    ac_rfl

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Path.Chain
end
