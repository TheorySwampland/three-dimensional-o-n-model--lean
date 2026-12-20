module

public import ONModel3D.StatisticalMechanics.LeeYang.Line
public import ONModel3D.StatisticalMechanics.LeeYang.Rayleigh

/-! A real direction through a complex base point and its derivative
for the two-variable Rayleigh comparison, continuity/last-axis.md,
lines 22–34. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.LeeYang

open MvPolynomial

variable {ι : Type*}

def complexLine (P : MvPolynomial ι ℝ) (x : ι → ℂ) (a : ι → ℝ) : Polynomial ℂ :=
  affineLineRestriction x (fun i => (a i : ℂ)) (MvPolynomial.map Complex.ofRealHom P)

theorem eval_complexLine (P : MvPolynomial ι ℝ) (x : ι → ℂ) (a : ι → ℝ) (t : ℂ) :
    (complexLine P x a).eval t =
      eval₂ Complex.ofRealHom (fun i => x i + t * (a i : ℂ)) P := by
  rw [complexLine, eval_affineLineRestriction, eval_map]
  simp only [mul_comm t]

theorem eval₂_ofReal (P : MvPolynomial ι ℝ) (x : ι → ℝ) :
    eval₂ Complex.ofRealHom (fun i => (x i : ℂ)) P = (eval x P : ℂ) :=
  (eval₂_comp Complex.ofRealHom x P).symm

variable [Fintype ι]

theorem derivative_complexLine (P : MvPolynomial ι ℝ) (x : ι → ℂ) (a : ι → ℝ) :
    (complexLine P x a).derivative = complexLine (dir a P) x a := by
  unfold complexLine affineLineRestriction
  induction P using MvPolynomial.induction_on with
  | C r => simp [dir_C]
  | add P Q hP hQ => simp only [dir_add, map_add, hP, hQ]
  | mul_X P i hP =>
    simp only [dir_mul, dir_X, map_add, map_mul, map_C, map_X, eval₂Hom_C, eval₂Hom_X',
      Polynomial.derivative_mul, Polynomial.derivative_C, Polynomial.derivative_X,
      zero_mul, zero_add, mul_one, hP, Complex.ofRealHom_eq_coe]

theorem hasDerivAt_eval₂ (P : MvPolynomial ι ℝ) (x a : ι → ℝ) :
    HasDerivAt (fun t : ℂ =>
      eval₂ Complex.ofRealHom (fun i => (x i : ℂ) + t * (a i : ℂ)) P)
      (eval x (dir a P) : ℂ) 0 := by
  simpa only [derivative_complexLine, eval_complexLine, zero_mul, add_zero, eval₂_ofReal]
    using (complexLine P (fun i => (x i : ℂ)) a).hasDerivAt 0

end QFTModel.ONModel3D.StatisticalMechanics.LeeYang
end
