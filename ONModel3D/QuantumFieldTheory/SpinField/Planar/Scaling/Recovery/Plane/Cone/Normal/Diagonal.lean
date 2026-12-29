module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Cone.Normal
import Mathlib.Tactic.Ring

/-! The diagonal difference and time evolution commute with their
adjoints. Their squared powers can be read as a single matrix element. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Cone

open ContinuousLinearMap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {A U : E →L[ℂ] E}

private theorem commute_star_unit (ha : IsSelfAdjoint A) (hc : Commute A U) : Commute A (star U) := by
  simpa only [ha.star_eq] using hc.star_star

omit [CompleteSpace E] in
private theorem commute_time (hc : Commute A U) (k : ℕ) :
    Commute (1 - A^2*U^2) (A^k) :=
  (Commute.one_left _).sub_left ((Commute.pow_pow_self A 2 k).mul_left (hc.symm.pow_pow 2 k))

private theorem commute_diagonals (ha : IsSelfAdjoint A) (hu : star U * U = 1)
    (hu' : U * star U = 1) (hc : Commute A U) :
    Commute (1 - A^2*U^2) (1 - A^2*(star U)^2) := by
  have hU : Commute U (star U) := hu'.trans hu.symm
  have hA := commute_star_unit ha hc
  have h₁ := (Commute.refl (A^2)).mul_right (hA.pow_pow 2 2)
  have h₂ := (hc.symm.pow_pow 2 2).mul_right (hU.pow_pow 2 2)
  exact (Commute.one_left _).sub_left ((Commute.one_right _).sub_right (h₁.mul_left h₂))

private theorem star_diagonal (ha : IsSelfAdjoint A) (hc : Commute A U) (k : ℕ) :
    star ((1 - A^2*U^2)*A^k) = (1 - A^2*(star U)^2)*A^k := by
  have hs := commute_star_unit ha hc
  simp only [star_mul, star_sub, star_one, star_pow, ha.star_eq, (hs.symm.pow_pow 2 2).eq]
  exact (commute_time hs k).symm.eq

theorem diagonal_normal (ha : IsSelfAdjoint A) (hu : star U * U = 1)
    (hu' : U * star U = 1) (hc : Commute A U) (L : ℕ) :
    IsStarNormal ((1 - A^2*U^2)*A^(2*L)) := by
  constructor
  rw [star_diagonal ha hc]
  have h := commute_diagonals ha hu hu' hc
  have h₁ := commute_time hc (2*L)
  have h₂ := commute_time (commute_star_unit ha hc) (2*L)
  exact (h.symm.mul_right h₂).mul_left (h₁.symm.mul_right (Commute.refl _))

theorem diagonal_square (ha : IsSelfAdjoint A) (hu : star U * U = 1)
    (hu' : U * star U = 1) (hc : Commute A U) (L m : ℕ) (x : E) :
    ‖((((1 - A^2*U^2)*A^(2*L))^m : E →L[ℂ] E) x)‖^2 =
      (inner ℂ x ((A^(4*m*L)*((1 - A^2*U^2)^m*(1 - A^2*(star U)^2)^m) : E →L[ℂ] E) x)).re := by
  let D := 1 - A^2*U^2
  let V := 1 - A^2*(star U)^2
  let T := A^(2*L)
  have hDV : Commute D V := commute_diagonals ha hu hu' hc
  have hDT : Commute D T := commute_time hc (2*L)
  have hVT : Commute V T := commute_time (commute_star_unit ha hc) (2*L)
  have hT : T^m*T^m = A^(4*m*L) := by
    rw [← pow_add]
    change (A^(2*L))^(m+m) = _
    rw [← pow_mul]
    congr 1
    ring
  have hprod : star ((D*T)^m) * (D*T)^m = A^(4*m*L)*(D^m*V^m) := by
    have hs : star (D*T) = V*T := star_diagonal ha hc (2*L)
    rw [star_pow, hs, hDT.mul_pow, hVT.mul_pow]
    calc
      V^m*T^m*(D^m*T^m) = V^m*D^m*(T^m*T^m) :=
        (hDT.symm.pow_pow m m).mul_mul_mul_comm _ _
      _ = T^m*T^m*(D^m*V^m) := by
        rw [(hDV.symm.pow_pow m m).eq, ← pow_two (T^m)]
        exact (((hDT.pow_pow m m).mul_left (hVT.pow_pow m m)).pow_right 2).eq
      _ = _ := by rw [hT]
  change ‖((D*T)^m) x‖^2 = (inner ℂ x ((A^(4*m*L)*(D^m*V^m)) x)).re
  rw [apply_norm_sq_eq_inner_adjoint_right, ← star_eq_adjoint, ← mul_def, hprod,
    RCLike.re_eq_complex_re]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Cone
end
