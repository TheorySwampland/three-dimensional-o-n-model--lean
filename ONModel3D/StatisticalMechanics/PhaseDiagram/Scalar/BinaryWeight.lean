module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.Binary
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The binary expansion of the plus box with any spin insertion,
continuity/scalar-variance/finite.md, lines 19–24. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.Binary

open scoped Classical
open ConstructiveQFT.Model.Ising3D.ScalingLimit (BoxConfig)
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin
open QFTModel.ONModel3D.Ising (spinEquiv)

variable {l : ℕ}

theorem expand (β : ℝ) (η : BoxConfig l) :
    boltzmann (bonds l) (term l) (fun _ => β) η =
      Real.cosh β ^ (bonds l).card * ∑ D : Bits l, mass (Real.tanh β) D * character D η := by
  let w (e : ↥(bonds l)) (b : Bool) :=
    if b then Real.tanh β * monomial (term l e.val) η else 1
  have h (e : ↥(bonds l)) :
      Real.exp (β * monomial (term l e.val) η) = Real.cosh β * ∑ b, w e b := by
    rw [exp_mul_monomial, Fintype.sum_bool]
    simp only [w, ↓reduceIte, Bool.false_eq_true, Real.tanh_eq_sinh_div_cosh]
    have hβ := Real.cosh_pos β
    field_simp
    ring
  rw [boltzmann, ← Finset.sum_coe_sort (bonds l) (fun e => β * monomial (term l e) η),
    Real.exp_sum]
  simp_rw [h]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_coe,
    Fintype.prod_sum w]
  refine congrArg (_ * ·) (Finset.sum_congr rfl fun D _ => ?_)
  rw [mass, character, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun e _ => by by_cases he : D e = true <;> simp [w, he]

theorem numerator_eq (l : ℕ) (β : ℝ) (p : Index l) :
    numerator (bonds l) (term l) (fun _ => β) p =
      (Real.cosh β ^ (bonds l).card * (Fintype.card (BoxConfig l):ℝ)) *
        ∑ D : Bits l with allowed p D, mass (Real.tanh β) D := by
  let c := Real.cosh β ^ (bonds l).card
  let m := mass (l := l) (Real.tanh β)
  calc
    _ = c * ∑ η : BoxConfig l, ∑ D : Bits l,
        m D * (monomial p η * character D η) := by
      rw [numerator, Finset.mul_sum]
      refine Finset.sum_congr rfl fun η _ => ?_
      rw [expand, mul_assoc, Finset.sum_mul]
      exact congrArg (c * ·) (Finset.sum_congr rfl fun D _ => by unfold m; ring)
    _ = _ := by
      rw [Finset.sum_comm, mul_assoc, Finset.sum_filter]
      conv_rhs => rhs; rw [Finset.mul_sum]
      refine congrArg (c * ·) (Finset.sum_congr rfl fun D _ => ?_)
      rw [← Finset.mul_sum, sum_character]
      by_cases h : allowed p D <;> simp [h, m, mul_comm]

theorem sum_allowed (l : ℕ) (β : ℝ) (p : Index l) :
    (∑ D : Bits l with allowed p D, mass (Real.tanh β) D) =
      k l β * expectation (bonds l) (term l) (fun _ => β) p := by
  have hz := ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin.partition_pos
    (bonds l) (term l) (fun _ => β)
  have hc : 0 < Real.cosh β ^ (bonds l).card * (Fintype.card (BoxConfig l):ℝ) :=
    mul_pos (pow_pos (Real.cosh_pos _) _) (Nat.cast_pos.mpr Fintype.card_pos)
  rw [k, expectation, div_mul_div_comm, mul_comm _ (numerator _ _ _ p), mul_div_mul_right _ _ hz.ne',
    numerator_eq l β p, mul_div_cancel_left₀ _ hc.ne']

theorem sum_zero (l : ℕ) (β : ℝ) :
    (∑ D : Bits l with allowed 0 D, mass (Real.tanh β) D) = k l β := by
  rw [sum_allowed, expectation, div_self
    (ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin.partition_pos _ _ _).ne', mul_one]

theorem sum_sourced (β : ℝ) {x y : Site} (hx : x ∈ box l) (hy : y ∈ box l) :
    (∑ D : Bits l with sourced D x y, mass (Real.tanh β) D) =
      k l β * readings (vol true β l) (pair x y) := by
  rw [vol_monomial true l β _ _ (fill_pair hx hy (fun _ => spinEquiv true)), strength_true]
  exact sum_allowed l β (atom l x + atom l y)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.Binary
end
