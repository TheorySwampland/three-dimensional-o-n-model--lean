module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Triangle.Square.Edge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Triangle.Compare.Angular
import Mathlib.Tactic.Ring

/-! The canonical angular partition of the triangular graph is precisely
the sewn weight of the two square spin tables. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Triangle

open Balance.Heat.Board
open NonGaussian (betaChi)
open StatisticalMechanics PhaseDiagram
open Scaling.Equator.Loop.Time.Light.Slab

private def edgeIndex (m L : ℕ+) :
    (Fin 3 × Fin 2 × Fin m.val × Fin m.val × ZMod L.val) ≃ Edge m L where
  toFun a := ((a.2.2.2.2,squareEquiv m (a.2.1,a.2.2.1,a.2.2.2.1)),a.1)
  invFun e :=
    let z := (squareEquiv m).symm e.1.2
    (e.2,z.1,z.2.1,z.2.2,e.1.1)
  left_inv := by
    rintro ⟨k,b,i,j,t⟩
    simp only [Equiv.symm_apply_apply]
  right_inv := by
    rintro ⟨⟨t,z⟩,k⟩
    simp only [Prod.mk.eta, Equiv.apply_symm_apply]

private theorem weight_prod {m L : ℕ+} {n : ℕ} (s : Point m L → Angular.Bits n) :
    (graph m L).weight Finset.univ (XY.points (Point m L) (Angular.canonical n ∘ s)) =
      ∏ e : Edge m L, Double.bond n (s ((graph m L).start e)) (s ((graph m L).stop e)) := by
  rw [Network.weight_sum, Real.exp_sum]
  refine Finset.prod_congr rfl fun e _ => ?_
  change Real.exp (betaChi * XY.re
    (XY.point (Angular.canonical n (s ((graph m L).start e))) /
      XY.point (Angular.canonical n (s ((graph m L).stop e))))) = _
  rw [← XY.inner_eq, Double.bond, Kernel.bond]

private theorem prod_wall_left (m : ℕ+) (w : Fin m.val → ℝ) :
    (∏ i : Fin m.val, ∏ j, if i = deep m then w j else 1) = ∏ j, w j := by
  rw [Finset.prod_comm]
  exact Finset.prod_congr rfl fun j _ => by simp

private theorem prod_wall_right (m : ℕ+) (w : Fin m.val → ℝ) :
    (∏ i, ∏ j : Fin m.val, if j = deep m then w i else 1) = ∏ i, w i :=
  Finset.prod_congr rfl fun i _ => by simp

private theorem x_weight {m L : ℕ+} {n : ℕ} (s : Point m L → Angular.Bits n) (b : Fin 2) :
    (∏ i, ∏ j, edgeColumn s b i j 1) =
      through m (link L n) (siteColumn s b) *
        ∏ j, if b = 0 then link L n (siteColumn s 0 (deep m) j) (siteColumn s 1 (deep m) j)
          else link L n (siteColumn s 0 0 j) (siteColumn s 0 j 0) := by
  simp only [edgeColumn_x, Finset.prod_mul_distrib, through]
  rw [prod_wall_left]

private theorem y_weight {m L : ℕ+} {n : ℕ} (s : Point m L → Angular.Bits n) (b : Fin 2) :
    (∏ i, ∏ j, edgeColumn s b i j 2) =
      through m (link L n) (turn m (siteColumn s b)) *
        ∏ i, if b = 0 then link L n (siteColumn s 0 i (deep m)) (siteColumn s 1 i (deep m))
          else link L n (siteColumn s 1 0 i) (siteColumn s 1 i 0) := by
  simp only [edgeColumn_y, Finset.prod_mul_distrib, through, turn]
  exact congrArg₂ (· * ·) Finset.prod_comm (prod_wall_right m _)

theorem weight_eq_sewn {m L : ℕ+} {n : ℕ} (s : Point m L → Angular.Bits n) :
    (graph m L).weight Finset.univ (XY.points (Point m L) (Angular.canonical n ∘ s)) =
      sewn m (verticalWeight L n) (link L n) (spinEquiv m L n s).1 (spinEquiv m L n s).2 := by
  rw [weight_prod, ← (edgeIndex m L).prod_comp]
  simp only [Fintype.prod_prod_type]
  change (∏ k : Fin 3, ∏ b : Fin 2, ∏ i, ∏ j, edgeColumn s b i j k) =
    sewn m (verticalWeight L n) (link L n) (siteColumn s 0) (siteColumn s 1)
  simp only [Fin.prod_univ_three, Fin.prod_univ_two, edgeColumn_time, x_weight, y_weight,
    ite_true, Fin.reduceEq, ite_false, sewn, bulk]
  ring

set_option synthInstance.maxSize 1024 in
theorem canonicalPartition_eq_board (m L : ℕ+) (n : ℕ) :
    (graph m L).canonicalPartition n Finset.univ = board m (verticalWeight L n) (link L n) := by
  let : Fintype (Point m L → Angular.Bits n) :=
    @Pi.instFintype (Point m L) (fun _ => Angular.Bits n)
      (fun x y => Classical.propDecidable (x = y)) inferInstance (fun _ => inferInstance)
  unfold Network.canonicalPartition board
  rw [Fintype.card_congr (spinEquiv m L n), Fintype.card_prod, Nat.cast_mul, mul_inv_rev, pow_two]
  congr 1
  calc
    _ = ∑ w : Field m (Column L n) × Field m (Column L n),
        sewn m (verticalWeight L n) (link L n) w.1 w.2 :=
      Fintype.sum_equiv (spinEquiv m L n) _ _ weight_eq_sewn
    _ = _ := Fintype.sum_prod_type
      (fun w : Field m (Column L n) × Field m (Column L n) =>
        sewn m (verticalWeight L n) (link L n) w.1 w.2)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Triangle
end
