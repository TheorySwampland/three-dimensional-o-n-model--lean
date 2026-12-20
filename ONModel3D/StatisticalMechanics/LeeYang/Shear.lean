module

public import ONModel3D.StatisticalMechanics.LeeYang.Line
public import ONModel3D.StatisticalMechanics.LeeYang.Perturb
import Mathlib.Tactic.Ring

/-! One of the homogeneous strict perturbations in continuity/cone-heat.md,
lines 38–43. Its linear multiplier is constant along lines parallel to e. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.LeeYang

open MvPolynomial

variable {ι : Type*} {d : ℕ} {P : MvPolynomial ι ℝ}

def skew (e : ι → ℝ) (i j : ι) : MvPolynomial ι ℝ :=
  C (e i) * X j - C (e j) * X i

theorem skew_homogeneous (e : ι → ℝ) (i j : ι) : (skew e i j).IsHomogeneous 1 :=
  ((isHomogeneous_C ι (e i)).mul (isHomogeneous_X ℝ j)).sub
    ((isHomogeneous_C ι (e j)).mul (isHomogeneous_X ℝ i))

theorem eval_skew (e : ι → ℝ) (i j : ι) (x : ι → ℝ) :
    eval x (skew e i j) = e i * x j - e j * x i := by
  simp [skew]

theorem line_skew (e : ι → ℝ) (i j : ι) (x : ι → ℝ) :
    affineLineRestriction x e (skew e i j) = Polynomial.C (eval x (skew e i j)) := by
  apply Polynomial.funext
  intro t
  rw [line_eval, Polynomial.eval_C, eval_skew, eval_skew]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem exists_skew {e x : ι → ℝ} {i : ι} (hi : e i ≠ 0)
    (hx : ∀ r : ℝ, x ≠ r • e) : ∃ j, eval x (skew e i j) ≠ 0 := by
  by_contra! h
  apply hx (x i / e i)
  funext j
  have hj := h j
  rw [eval_skew, sub_eq_zero] at hj
  rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hi, mul_comm (x j),
    mul_comm (x i)]
  exact hj

variable [Fintype ι]

def shear (e : ι → ℝ) (i j : ι) (δ : ℝ) (P : MvPolynomial ι ℝ) : MvPolynomial ι ℝ :=
  P + C δ * skew e i j * dir e P

theorem shear_homogeneous (e : ι → ℝ) (i j : ι) (δ : ℝ) (hd : 0 < d)
    (hP : P.IsHomogeneous d) : (shear e i j δ P).IsHomogeneous d := by
  apply hP.add
  have h := ((isHomogeneous_C ι δ).mul (skew_homogeneous e i j)).mul (dir_homogeneous e hP)
  rwa [show 0 + 1 + (d-1) = d by omega] at h

theorem line_shear (e : ι → ℝ) (i j : ι) (δ : ℝ) (P : MvPolynomial ι ℝ) (x : ι → ℝ) :
    affineLineRestriction x e (shear e i j δ P) =
      perturb (δ * eval x (skew e i j)) (affineLineRestriction x e P) := by
  rw [shear, line_add, line_mul, line_mul, line_C, line_skew, perturb, derivative_line, map_mul]

theorem eval_shear_at (e : ι → ℝ) (i j : ι) (δ : ℝ) (P : MvPolynomial ι ℝ) :
    eval e (shear e i j δ P) = eval e P := by
  simp [shear, eval_skew, mul_comm (e i) (e j)]

theorem shear_zero (e : ι → ℝ) (i j : ι) (P : MvPolynomial ι ℝ) :
    shear e i j 0 P = P := by simp [shear]

theorem line_iterate_shear (e : ι → ℝ) (i j : ι) (δ : ℝ) (P : MvPolynomial ι ℝ)
    (x : ι → ℝ) (n : ℕ) :
    affineLineRestriction x e ((shear e i j δ)^[n] P) =
      (perturb (δ * eval x (skew e i j)))^[n] (affineLineRestriction x e P) := by
  have he : Function.Semiconj (affineLineRestriction x e) (shear e i j δ)
      (perturb (δ * eval x (skew e i j))) := fun Q => line_shear e i j δ Q x
  exact he.iterate_right n P

theorem iterate_shear_homogeneous (e : ι → ℝ) (i j : ι) (δ : ℝ) (hd : 0 < d)
    (hP : P.IsHomogeneous d) (n : ℕ) : ((shear e i j δ)^[n] P).IsHomogeneous d := by
  induction n with
  | zero => exact hP
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact shear_homogeneous e i j δ hd ih

theorem eval_iterate_shear_at (e : ι → ℝ) (i j : ι) (δ : ℝ) (P : MvPolynomial ι ℝ)
    (n : ℕ) : eval e ((shear e i j δ)^[n] P) = eval e P := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', eval_shear_at, ih]

end QFTModel.ONModel3D.StatisticalMechanics.LeeYang
end
end
