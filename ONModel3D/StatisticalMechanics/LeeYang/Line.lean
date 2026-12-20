module

public import ONModel3D.StatisticalMechanics.LeeYang.Hyperbolic
public import Mathlib.RingTheory.MvPolynomial.EulerIdentity
public import Mathlib.Topology.Algebra.MvPolynomial
public import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-! Directional derivatives and affine line restrictions for the homogeneous
perturbation in continuity/cone-heat.md, lines 28–47. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.LeeYang

open Filter
open scoped Topology

open MvPolynomial

variable {ι : Type*} {d : ℕ} {P Q : MvPolynomial ι ℝ} {e x v : ι → ℝ}

def Strict (P : MvPolynomial ι ℝ) (e : ι → ℝ) : Prop :=
  P.HyperbolicAt e ∧ ∀ x : ι → ℝ, (∀ r : ℝ, x ≠ r • e) →
    (affineLineRestriction x e P).roots.Nodup

theorem line_eval (P : MvPolynomial ι ℝ) (x e : ι → ℝ) (t : ℝ) :
    (affineLineRestriction x e P).eval t = eval (x + t • e) P := by
  rw [eval_affineLineRestriction]
  apply congrArg (fun z => eval z P)
  funext i
  simp [mul_comm]

theorem line_zero (P : MvPolynomial ι ℝ) (x e : ι → ℝ) :
    (affineLineRestriction x e P).eval 0 = eval x P := by simp

theorem line_add (P Q : MvPolynomial ι ℝ) (x e : ι → ℝ) :
    affineLineRestriction x e (P + Q) =
      affineLineRestriction x e P + affineLineRestriction x e Q :=
  map_add _ _ _

theorem line_mul (P Q : MvPolynomial ι ℝ) (x e : ι → ℝ) :
    affineLineRestriction x e (P * Q) =
      affineLineRestriction x e P * affineLineRestriction x e Q :=
  map_mul _ _ _

theorem line_C (r : ℝ) (x e : ι → ℝ) : affineLineRestriction x e (C r) = Polynomial.C r :=
  eval₂Hom_C _ _ _

theorem line_X (i : ι) (x e : ι → ℝ) :
    affineLineRestriction x e (X i) = Polynomial.C (x i) + Polynomial.C (e i) * Polynomial.X :=
  by simp [affineLineRestriction]

variable [Fintype ι]

def dir (e : ι → ℝ) (P : MvPolynomial ι ℝ) := ∑ i, C (e i) * pderiv i P

theorem dir_add (e : ι → ℝ) (P Q : MvPolynomial ι ℝ) :
    dir e (P+Q) = dir e P + dir e Q := by
  simp only [dir,map_add,mul_add,Finset.sum_add_distrib]

theorem dir_sub (e : ι → ℝ) (P Q : MvPolynomial ι ℝ) :
    dir e (P-Q) = dir e P - dir e Q := by
  simp only [dir,map_sub,mul_sub,Finset.sum_sub_distrib]

theorem dir_mul (e : ι → ℝ) (P Q : MvPolynomial ι ℝ) :
    dir e (P*Q) = dir e P * Q + P * dir e Q := by
  simp only [dir,pderiv_mul,mul_add,Finset.sum_add_distrib,Finset.sum_mul,Finset.mul_sum]
  simp only [mul_assoc, mul_left_comm P (C _)]

theorem dir_C (e : ι → ℝ) (a : ℝ) : dir e (C a) = 0 := by simp [dir]

theorem dir_X (e : ι → ℝ) (i : ι) : dir e (X i) = C (e i) := by
  classical
  simp [dir,pderiv_X,Pi.single_apply]

theorem dir_homogeneous (e : ι → ℝ) (hP : P.IsHomogeneous d) :
    (dir e P).IsHomogeneous (d-1) := by
  refine IsHomogeneous.sum _ _ _ (fun i _ => ?_)
  simpa only [zero_add] using (isHomogeneous_C (σ := ι) (e i)).mul
    (hP.pderiv (i := i))

theorem derivative_line (P : MvPolynomial ι ℝ) (x e : ι → ℝ) :
    (affineLineRestriction x e P).derivative = affineLineRestriction x e (dir e P) := by
  induction P using MvPolynomial.induction_on with
  | C r => simp [dir_C, affineLineRestriction]
  | add P Q hP hQ =>
    rw [line_add,Polynomial.derivative_add,hP,hQ,dir_add,line_add]
  | mul_X P i hP =>
    rw [line_mul,Polynomial.derivative_mul,hP,dir_mul,line_add,line_mul,line_mul,dir_X,line_C,line_X]
    simp

theorem hasDerivAt_line (P : MvPolynomial ι ℝ) (x e : ι → ℝ) (t : ℝ) :
    HasDerivAt (fun u : ℝ => eval (x + u • e) P) (eval (x + t • e) (dir e P)) t := by
  simpa only [derivative_line,line_eval] using (affineLineRestriction x e P).hasDerivAt t

end QFTModel.ONModel3D.StatisticalMechanics.LeeYang
end
