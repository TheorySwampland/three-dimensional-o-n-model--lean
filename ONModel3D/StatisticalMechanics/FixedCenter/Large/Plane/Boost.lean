module

public import ONModel3D.StatisticalMechanics.LeeYang.Stable
import Mathlib.Tactic.Ring

/-! Invariance of the wave approximants under hyperbolic rotations in the
plane of the distinguished axis and one spatial axis. For complex angles
these are the common rotations of the charged plane used in
longitudinal-zero/balance.md, lines 27–39. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Plane

open MvPolynomial LeeYang

variable {I : Type*} {N : ℕ+} {a j : Fin N}

/-- The linear change of the coordinates along `a` and `j` at every site. -/
def turn {K : Type*} [CommRing K] (a j : Fin N) (c d : K) (z : Axis I N → K) : Axis I N → K
  | none => z none
  | some (i,k) =>
    if k = a then c * z (some (i,a)) + d * z (some (i,j))
    else if k = j then d * z (some (i,a)) + c * z (some (i,j))
    else z (some (i,k))

theorem turn_add {K : Type*} [CommRing K] (c d : K) (x y : Axis I N → K) :
    turn a j c d (x+y) = turn a j c d x + turn a j c d y := by
  funext k
  rcases k with _ | ⟨i,k⟩
  · rfl
  · simp only [turn, Pi.add_apply]
    split_ifs <;> ring

theorem turn_smul {K : Type*} [CommRing K] (c d t : K) (x : Axis I N → K) :
    turn a j c d (t • x) = t • turn a j c d x := by
  funext k
  rcases k with _ | ⟨i,k⟩
  · rfl
  · simp only [turn, Pi.smul_apply, smul_eq_mul]
    split_ifs <;> ring

/-- Values of a real polynomial do not change under real hyperbolic rotations. -/
def Invariant (a j : Fin N) (P : MvPolynomial (Axis I N) ℝ) : Prop :=
  ∀ (s : ℝ) (x : Axis I N → ℝ), eval (turn a j (Real.cosh s) (Real.sinh s) x) P = eval x P

theorem Invariant.C (r : ℝ) : Invariant a j (C r : MvPolynomial (Axis I N) ℝ) := fun s x => by simp

theorem Invariant.add {P Q : MvPolynomial (Axis I N) ℝ} (hP : Invariant a j P)
    (hQ : Invariant a j Q) : Invariant a j (P+Q) := fun s x => by rw [map_add, map_add, hP, hQ]

theorem Invariant.mul {P Q : MvPolynomial (Axis I N) ℝ} (hP : Invariant a j P)
    (hQ : Invariant a j Q) : Invariant a j (P*Q) := fun s x => by rw [map_mul, map_mul, hP, hQ]

theorem Invariant.sum {T : Type*} (S : Finset T) {P : T → MvPolynomial (Axis I N) ℝ}
    (hP : ∀ t ∈ S, Invariant a j (P t)) : Invariant a j (∑ t ∈ S, P t) := fun s x => by
  rw [map_sum, map_sum]
  exact Finset.sum_congr rfl fun t ht => hP t ht s x

theorem Invariant.prod {T : Type*} (S : Finset T) {P : T → MvPolynomial (Axis I N) ℝ}
    (hP : ∀ t ∈ S, Invariant a j (P t)) : Invariant a j (∏ t ∈ S, P t) := fun s x => by
  rw [map_prod, map_prod]
  exact Finset.prod_congr rfl fun t ht => hP t ht s x

theorem Invariant.pow {P : MvPolynomial (Axis I N) ℝ} (hP : Invariant a j P) (n : ℕ) :
    Invariant a j (P^n) := fun s x => by rw [map_pow, map_pow, hP]

theorem invariant_aux (I : Type*) (a j : Fin N) : Invariant (I := I) a j (X none) :=
  fun s x => by rw [eval_X, eval_X, turn]

theorem invariant_quadratic (haj : a ≠ j) (i : I) : Invariant a j (quadratic a i) := by
  intro s x
  have hj : j ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨haj.symm, Finset.mem_univ _⟩
  rw [eval_quadratic, eval_quadratic, ← Finset.sum_erase_add _ _ hj,
    ← Finset.sum_erase_add (Finset.univ.erase a) _ hj]
  have he : (∑ k ∈ (Finset.univ.erase a).erase j,
      (turn a j (Real.cosh s) (Real.sinh s) x (some (i,k)))^2) =
        ∑ k ∈ (Finset.univ.erase a).erase j, (x (some (i,k)))^2 := by
    refine Finset.sum_congr rfl fun k hk => ?_
    have h := Finset.mem_erase.mp hk
    rw [turn, ite_eq_right (Finset.mem_erase.mp h.2).1, ite_eq_right h.1]
  rw [he]
  simp only [turn, ite_true, ite_eq_right haj.symm]
  linear_combination ((x (some (i,a)))^2 - (x (some (i,j)))^2) * Real.cosh_sq_sub_sinh_sq s

theorem invariant_siteSeed (haj : a ≠ j) (m : ℕ) (i : I) : Invariant a j (siteSeed a m i) :=
  .sum _ fun _ _ => ((Invariant.C _).mul (((Invariant.C _).mul
    (invariant_quadratic haj i)).pow _)).mul (((invariant_aux I a j).pow 2).pow _)

variable [Fintype I]

theorem invariant_initial (I : Type*) [Fintype I] (haj : a ≠ j) (m : ℕ) :
    Invariant a j (initial I a m) := .prod _ fun i _ => invariant_siteSeed haj m i

theorem dir_vector_add (x y : Axis I N → ℝ) (P : MvPolynomial (Axis I N) ℝ) :
    dir (x+y) P = dir x P + dir y P := by
  simp only [dir, Pi.add_apply, C_add, add_mul, Finset.sum_add_distrib]

theorem dir_vector_smul (t : ℝ) (x : Axis I N → ℝ) (P : MvPolynomial (Axis I N) ℝ) :
    dir (t • x) P = MvPolynomial.C t * dir x P := by
  simp only [dir, Pi.smul_apply, smul_eq_mul, C_mul, mul_assoc, Finset.mul_sum]

theorem eval_dir_turn {P Q : MvPolynomial (Axis I N) ℝ} {c d : ℝ}
    (h : ∀ x, eval (turn a j c d x) Q = eval x P) (e x : Axis I N → ℝ) :
    eval (turn a j c d x) (dir (turn a j c d e) Q) = eval x (dir e P) := by
  have hq := hasDerivAt_line Q (turn a j c d x) (turn a j c d e) 0
  have hp := hasDerivAt_line P x e 0
  simp only [← turn_smul, ← turn_add, h, zero_smul, add_zero] at hq hp
  exact hq.unique hp

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Plane
end
