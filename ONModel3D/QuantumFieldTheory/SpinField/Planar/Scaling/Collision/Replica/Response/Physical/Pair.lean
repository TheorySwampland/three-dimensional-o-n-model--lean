module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Response.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Mean.Basic
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Positive.Angle

/-! In the physical pair the two same-layer dipoles enter positively
and the two cross-layer dipoles negatively. This gives precisely the
sine-coordinate signal of the folded cost. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Response

open NonGaussian.Bridge StatisticalMechanics.PhaseDiagram
open Endpoint.Fold (first second signal)
open XY (doubleAngles)
open scoped ComplexConjugate

variable {I E : Type}

theorem overlap_half_double (z : Sample I) (i : I) :
    overlap (doubleAngles I z) i / 2 = 1 - 2 * second 1 z i ^ 2 := by
  have h := XY.real_div (z.2 i) (z.2 i)
  rw [div_self', show XY.re 1 = 1 by simp [XY.re]] at h
  rw [Positive.overlap_double, Positive.profile, XY.real_mul, second, Pi.one_apply, one_mul]
  linarith only [h]

private theorem same_site (z : Sample I) (i : I) :
    spin (doubleAngles I z) (true, i) * spin (doubleAngles I z) (false, i) =
      ((z.1 i ^ 2 : Circle) : ℂ) := by
  change ((z.1 i / z.2 i : Circle) : ℂ) * ((z.1 i * z.2 i : Circle) : ℂ) = _
  rw [← Circle.coe_mul, div_mul_eq_mul_div, ← mul_assoc, mul_div_cancel_right, sq]

theorem common_double (z : Sample I) (i j : I) :
    word (spin (doubleAngles I z)) [(true, i), (false, i)] [(true, j), (false, j)] =
      XY.re ((z.1 i / z.1 j) ^ 2) := by
  simp only [word, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  rw [same_site, same_site, ← Circle.coe_inv_eq_conj, ← Circle.coe_mul,
    ← div_eq_mul_inv, ← div_pow]
  rfl

private theorem sine_word (s : Sample I) (i j : I) :
    word (spin s) [(true, i)] [(true, j)] + word (spin s) [(false, i)] [(false, j)] -
      word (spin s) [(true, i)] [(false, j)] - word (spin s) [(false, i)] [(true, j)] =
      word (folded s) [(false, i)] [(false, j)] := by
  simp only [word, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    spin, folded, map_mul, map_sub, Complex.conj_I]
  rw [show ∀ a b : ℂ, Complex.I * a * (-Complex.I * b) = a * b from by
    intro a b
    rw [mul_mul_mul_comm, mul_neg, Complex.I_mul_I, neg_neg, one_mul]]
  simp only [sub_mul, mul_sub, Complex.sub_re]
  ring

theorem signal_double (z : Sample I) (i j : I) :
    (word (spin (doubleAngles I z)) [(true, i)] [(true, j)] +
      word (spin (doubleAngles I z)) [(false, i)] [(false, j)] -
      word (spin (doubleAngles I z)) [(true, i)] [(false, j)] -
      word (spin (doubleAngles I z)) [(false, i)] [(true, j)]) / 2 =
      signal z.1 (second 1 z) i j := by
  rw [sine_word]
  simp only [word, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    Positive.folded_double, map_mul, Complex.conj_ofReal]
  rw [mul_mul_mul_comm, ← Circle.coe_inv_eq_conj, ← Circle.coe_mul, ← div_eq_mul_inv,
    ← Complex.ofReal_mul, Complex.re_mul_ofReal]
  simp only [signal, second, Pi.one_apply, one_mul, Positive.coord, XY.re]
  ring

theorem continuous_physicalPair (G : ℝ) (i j : I) : Continuous (physicalPair G i j) := by
  have hw (p n : List (Bool × I)) := continuous_word (continuous_spin (I := I)) p n
  exact ((((continuous_overlap i).div_const 2).mul ((continuous_overlap j).div_const 2)).add
    ((hw _ _).div_const 2) |>.sub (continuous_const.mul
      (((((hw _ _).add (hw _ _)).sub (hw _ _)).sub (hw _ _)).div_const 2))).add continuous_const

theorem physicalPair_double (G : ℝ) (i j : I) (z : Sample I) :
    physicalPair G i j (doubleAngles I z) = pair G i j z.1 (second 1 z) := by
  rw [physicalPair, overlap_half_double, overlap_half_double, common_double, signal_double]
  rfl

variable [Fintype I]

theorem continuous_field (w : I → ℝ) : Continuous (field w) :=
  continuous_finsetSum _ fun i _ => continuous_const.mul ((continuous_overlap i).div_const 2)

theorem field_double (w : I → ℝ) (z : Sample I) :
    field w (doubleAngles I z) = probe w z.1 (second 1 z) := by
  simp only [field, probe, overlap_half_double]

variable [Fintype E] (g : Graph I E)

theorem continuous_physicalCost (w : I → ℝ) (A : Finset (I × I)) (K t : ℝ) :
    Continuous (physicalCost g w A K t) := by
  have h (i : I) := (continuous_overlap i).div_const 2
  apply continuous_const.mul
  refine (continuous_const.mul (continuous_finsetSum _ fun ij _ => ?_)).add
    (continuous_const.mul (continuous_finsetSum _ fun a _ => ?_))
  · exact continuous_const.mul (continuous_physicalPair _ _ _)
  · exact continuous_const.mul (((h a.1).mul (h a.2.1)).mul (h a.2.2))

theorem physicalCost_double (w : I → ℝ) (A : Finset (I × I)) (K t : ℝ) (z : Sample I) :
    physicalCost g w A K t (doubleAngles I z) = cost g w A K t z.1 (second 1 z) := by
  simp only [physicalCost, cost, physicalPair_double, overlap_half_double, triple]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Response
