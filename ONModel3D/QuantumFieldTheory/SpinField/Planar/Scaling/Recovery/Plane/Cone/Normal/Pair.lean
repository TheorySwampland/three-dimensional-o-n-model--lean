module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Cone.Normal.Diagonal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Cone.Mixed.Axis

/-! The squared norm of a diagonal difference is the mixed finite
difference of its two-variable matrix element. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Cone

private theorem delta_monomial {S : Type*} [Ring S] (a : S) (g : S → ℝ)
    (hg : ∀ x y, g (x-y) = g x - g y) (n i : ℕ) :
    (delta 1 ^ n) (fun j => g (a^j)) i = g (a^i*(1-a)^n) := by
  induction n generalizing i with
  | zero =>
    rw [pow_zero, pow_zero, mul_one]
    rfl
  | succ n ih =>
    rw [pow_succ' (delta 1)]
    change delta 1 ((delta 1 ^ n) (fun j => g (a^j))) i = _
    rw [delta_apply, ih, ih, ← hg]
    congr 1
    rw [pow_succ' (1-a), ← mul_assoc, mul_sub, mul_one, sub_mul, pow_succ a i]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

def moments (A U : E →L[ℂ] E) (L m : ℕ) (x : E) (i j : ℕ) : ℝ :=
  (inner ℂ x ((A^(4*m*L)*((A^2*U^2)^i*(A^2*(star U)^2)^j) : E →L[ℂ] E) x)).re

theorem diagonal_moments {A U : E →L[ℂ] E} (ha : IsSelfAdjoint A) (hu : star U * U = 1)
    (hu' : U * star U = 1) (hc : Commute A U) (L m : ℕ) (x : E) :
    ‖((((1 - A^2*U^2)*A^(2*L))^m : E →L[ℂ] E) x)‖^2 =
      (Mixed.dx 1 ^ m * Mixed.dy 1 ^ m) (moments A U L m x) 0 0 := by
  let B := A^2*U^2
  let C := A^2*(star U)^2
  let g (Y : E →L[ℂ] E) := (inner ℂ x ((A^(4*m*L)*Y : E →L[ℂ] E) x)).re
  have hg (Y Z : E →L[ℂ] E) : g (Y-Z) = g Y - g Z := by
    simp only [g, mul_sub, sub_apply, inner_sub_right, Complex.sub_re]
  let f (i j : ℕ) := g (B^i*C^j)
  have hy (i : ℕ) : (Mixed.dy 1 ^ m) f i 0 = g (B^i*(1-C)^m) := by
    rw [Mixed.dy_power]
    simpa only [f, pow_zero, one_mul] using delta_monomial C (fun Y => g (B^i*Y))
      (fun Y Z => by rw [mul_sub, hg]) m 0
  rw [diagonal_square ha hu hu' hc L m x]
  change g ((1-B)^m*(1-C)^m) = (Mixed.dx 1 ^ m) ((Mixed.dy 1 ^ m) f) 0 0
  rw [Mixed.dx_power]
  simp_rw [hy]
  symm
  simpa only [pow_zero, one_mul] using delta_monomial B (fun Y => g (Y*(1-C)^m))
    (fun Y Z => by rw [sub_mul, hg]) m 0

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Cone
end
