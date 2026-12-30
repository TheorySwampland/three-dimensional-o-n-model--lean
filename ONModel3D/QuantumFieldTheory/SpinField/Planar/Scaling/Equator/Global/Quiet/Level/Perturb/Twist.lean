module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Perturb.Orbit
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Perturb.Linear
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Tactic.Module
import Mathlib.Tactic.NoncommRing

/-! The entire cocycle of a self-adjoint element with an entire modular
orbit. At real times it is unitary, and it changes the modular group into
the group with the perturbed generator. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Perturb

open Complex Set
open UniqueCFT.Modular
open scoped ComplexConjugate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {M : VonNeumannAlgebra E} {Ω : E} {h : Cyclic M Ω} {h' : Cyclic M.commutant Ω}
    {V A W : ℂ → E →L[ℂ] E}

/-- The solution A of the linear equation of an orbit V, and its inverse W. -/
structure Twist (h : Cyclic M Ω) (h' : Cyclic M.commutant Ω) (V A W : ℂ → E →L[ℂ] E) : Prop where
  orbit : Orbit h h' V
  self : ∀ z, star (V (conj z)) = V z
  zero : A 0 = 1
  deriv : ∀ z, HasDerivAt A (A z * (I • V z)) z
  back : ∀ z, HasDerivAt W (-((I • V z) * W z)) z
  right : ∀ z, A z * W z = 1
  left : ∀ z, W z * A z = 1

theorem exists_twist (hV : Orbit h h' V) (hs : ∀ z, star (V (conj z)) = V z) :
    ∃ A W, Twist h h' V A W := by
  have he : Differentiable ℂ fun z => I • V z := hV.entire.const_smul I
  obtain ⟨A,h₀,hA⟩ := exists_solution he
  obtain ⟨W,hW,hi⟩ := exists_inverse he h₀ hA
  exact ⟨A,W,hV,hs,h₀,hA,hW,fun z => (hi z).1,fun z => (hi z).2⟩

private theorem push_eq (U : E ≃ₗᵢ[ℂ] E) (X : E →L[ℂ] E) :
    U.conjStarAlgEquiv X = U.toContinuousLinearEquiv.toContinuousLinearMap * X *
      U.symm.toContinuousLinearEquiv.toContinuousLinearMap := rfl

private theorem push_deriv (U : E ≃ₗᵢ[ℂ] E) {F : ℂ → E →L[ℂ] E} {D : E →L[ℂ] E} {z : ℂ}
    (hF : HasDerivAt F D z) :
    HasDerivAt (fun z => U.conjStarAlgEquiv (F z)) (U.conjStarAlgEquiv D) z := by
  simp only [push_eq]
  exact (hF.const_mul _).mul_const _

namespace Twist

variable (T : Twist h h' V A W)

include T

theorem entire : Differentiable ℂ A := fun z => (T.deriv z).differentiableAt

theorem back_entire : Differentiable ℂ W := fun z => (T.back z).differentiableAt

theorem back_zero : W 0 = 1 := by
  have hr := T.right 0
  rwa [T.zero, one_mul] at hr

/-- The reflected adjoint is the inverse. -/
theorem star_eq (z : ℂ) : star (A (conj z)) = W z := by
  have hF (z : ℂ) : HasDerivAt (fun z => star (A (conj z))) (-((I • V z) * star (A (conj z)))) z := by
    have hd := (T.deriv (conj z)).star_conj
    rw [conj_conj] at hd
    refine hd.congr_deriv ?_
    rw [star_mul, star_smul, T.self, RCLike.star_def, conj_I, neg_smul, neg_mul]
  have hc := constant (F := fun z => A z * star (A (conj z))) (fun z => by
    refine ((T.deriv z).mul (hF z)).congr_deriv ?_
    rw [mul_neg, mul_assoc, add_neg_cancel]) z
  rw [map_zero, T.zero, star_one, mul_one] at hc
  rw [← one_mul (star _), ← T.left z, mul_assoc, hc, mul_one]

theorem star_back (z : ℂ) : star (W (conj z)) = A z := by
  rw [← T.star_eq, conj_conj, star_star]

theorem commute {Y : E →L[ℂ] E} (hY : Y ∈ M.commutant) (z : ℂ) : A z * Y = Y * A z := by
  have hv (z : ℂ) : (I • V z) * Y = Y * (I • V z) := by
    rw [smul_mul_assoc, mul_smul_comm,
      VonNeumannAlgebra.mem_commutant_iff.mp hY _ (T.orbit.mem z)]
  have hc := constant (F := fun z => A z * Y * W z) (fun z => by
    refine (((T.deriv z).mul_const Y).mul (T.back z)).congr_deriv ?_
    rw [mul_neg, mul_assoc (A z) (I • V z) Y, hv]
    simp only [mul_assoc]
    rw [add_neg_cancel]) z
  rw [T.zero, T.back_zero, one_mul, mul_one] at hc
  rw [← mul_one (A z * Y), ← T.left z, ← mul_assoc, hc]

theorem mem (z : ℂ) : A z ∈ M := by
  rw [← VonNeumannAlgebra.commutant_commutant M]
  exact VonNeumannAlgebra.mem_commutant_iff.mpr fun Y hY => (T.commute hY z).symm

theorem back_mem (z : ℂ) : W z ∈ M := by
  rw [← T.star_eq]
  exact star_mem (T.mem _)

/-- The cocycle equation. -/
theorem shift (t : ℝ) (z : ℂ) :
    A (z + t) = A t * (unitary (standard h h') t).conjStarAlgEquiv (A z) := by
  let U := unitary (standard h h') t
  have hd (z : ℂ) : HasDerivAt (fun z : ℂ => A (z + t)) (A (z+t) * (I • V (z+t))) z :=
    (T.deriv (z + t)).comp_add_const z (t:ℂ)
  have hc := constant (F := fun z => A (z + t) * U.conjStarAlgEquiv (W z)) (fun z => by
    refine ((hd z).mul (push_deriv U (T.back z))).congr_deriv ?_
    rw [T.orbit.move, map_neg, map_mul, map_smul, mul_neg, mul_assoc, add_neg_cancel]) z
  rw [zero_add, T.back_zero, map_one, mul_one] at hc
  rw [← hc, mul_assoc, ← map_mul, T.left, map_one, mul_one]

theorem back_shift (t : ℝ) (z : ℂ) :
    W (z + t) = (unitary (standard h h') t).conjStarAlgEquiv (W z) * W t := by
  rw [← T.star_eq, map_add, conj_ofReal, T.shift, star_mul, ← map_star, T.star_eq]
  congr 1
  rw [← T.star_eq, conj_ofReal]

/-- At real times the cocycle is unitary. -/
theorem real_norm (t : ℝ) (x : E) : ‖A t x‖ = ‖x‖ := by
  have hs : star (A t) * A t = 1 := by
    have he := T.star_eq t
    rw [conj_ofReal] at he
    rw [he, T.left]
  have hi : inner ℂ (A t x) (A t x) = inner ℂ x x := by
    rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
      ← mul_apply_eq_comp, hs, one_apply_eq_self]
  rw [@norm_eq_sqrt_re_inner ℂ, hi, ← @norm_eq_sqrt_re_inner ℂ]

/-- The orbit of a value of the cocycle. -/
theorem orbit_at (t : ℝ) : Orbit h h' fun z => W z * A (z + t) where
  entire := T.back_entire.mul (T.entire.comp (by fun_prop))
  mem z := mul_mem (T.back_mem z) (T.mem _)
  move s z := by
    rw [T.back_shift, add_right_comm, T.shift s, mul_assoc, ← mul_assoc (W s), T.left, one_mul,
      map_mul]

theorem back_orbit_at (t : ℝ) : Orbit h h' fun z => W (z + t) * A z where
  entire := (T.back_entire.comp (by fun_prop)).mul T.entire
  mem z := mul_mem (T.back_mem _) (T.mem z)
  move s z := by
    rw [add_right_comm, T.back_shift s, T.shift s, mul_assoc, ← mul_assoc (W s), T.left, one_mul,
      map_mul]

end Twist
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Perturb
