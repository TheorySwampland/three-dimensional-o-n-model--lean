module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Move.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Series.Step

/-! Control the composition and right derivative at a fixed order. Only the finite jet of the shifted measured column is needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag

open Filter Asymptotics Finset Meet Selection.Path Selection.Path.Series
open Move Secant
open scoped Topology Ring

variable {σ X E F G : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {l : Filter σ} {a : σ → ℝ} {v : Family σ X X}
    {p q : Family σ X E} {n : ℕ}

theorem transfer_difference (hv : BoundedCoeff l v)
    (hp : ∀ i ≤ n, (fun z => p z i - q z i) =O[l] a) :
    (fun z => Move.transfer p v z n - Move.transfer q v z n) =O[l] a := by
  have hu := renewal_bound hv
  have he (z) : Move.transfer p v z n - Move.transfer q v z n = Move.transfer (p-q) v z n := by
    rw [Move.transfer,Move.transfer,Move.transfer,FormalMultilinearSeries.comp,
      FormalMultilinearSeries.comp,FormalMultilinearSeries.comp,← sum_sub_distrib]
    refine sum_congr rfl fun _ _ => ?_
    ext x
    rfl
  simp_rw [he]
  refine IsBigO.fun_sum (s := univ)
    (A := fun c : Composition n => fun z => ((p-q) z).compAlongComposition (Move.renewal v z) c) ?_
  intro c _
  have h : (fun z => ∏ i, ‖Move.renewal v z (c.blocksFun i)‖) =O[l] fun _ => (1:ℝ) := by
    simpa only [prod_const_one] using IsBigO.finsetProd (s := univ)
      (f := fun i z => ‖Move.renewal v z (c.blocksFun i)‖) (g := fun _ _ => (1:ℝ))
      (l := l) (fun i _ => (hu _).norm_left)
  refine (IsBigO.of_norm_le fun z =>
    ((p-q) z).compAlongComposition_norm (Move.renewal v z) c).trans ?_
  simpa only [mul_one,Pi.sub_apply,FormalMultilinearSeries.sub_apply] using! (hp c.length c.length_le).norm_left.mul h

theorem product_difference (L : E →L[ℝ] F →L[ℝ] G)
    {r : Family σ X F} (hr : BoundedCoeff l r)
    (hp : ∀ i ≤ n, (fun z => p z i - q z i) =O[l] a) :
    (fun z => Series.product L p r z n - Series.product L q r z n) =O[l] a := by
  have he (z) : Series.product L p r z n - Series.product L q r z n =
      Series.product L (p-q) r z n := by
    rw [Series.product,Series.product,Series.product,← sum_sub_distrib]
    refine sum_congr rfl fun i hi => ?_
    simp only [dite_eq_left (Nat.le_of_lt_succ (mem_range.mp hi))]
    have hd (M : E →L[ℝ] X [×(n-i)]→L[ℝ] G) :
        M.compContinuousMultilinearMap (p z i - q z i) =
          M.compContinuousMultilinearMap (p z i) - M.compContinuousMultilinearMap (q z i) := by
      ext1 x
      change M (p z i x - q z i x) = _
      rw [map_sub]
      rfl
    unfold Series.block
    simp only [Pi.sub_apply,FormalMultilinearSeries.sub_apply,hd]
    ext1 y
    rfl
  simp_rw [he]
  unfold Series.product
  refine IsBigO.fun_sum (A := fun i z => if hi : i ≤ n then
    Series.block L (Nat.add_sub_of_le hi) ((p-q) z i) (r z (n-i)) else 0) ?_
  intro i hi
  have h := Nat.le_of_lt_succ (mem_range.mp hi)
  simp only [dite_eq_left h]
  refine (IsBigO.of_norm_le fun z => Series.block_bound L (Nat.add_sub_of_le h)
    ((p-q) z i) (r z (n-i))).trans ?_
  simpa only [mul_one,Pi.sub_apply,FormalMultilinearSeries.sub_apply] using! (((hp i h).norm_left.const_mul_left ‖L‖).mul (hr (n-i)).norm_left)

theorem carry_difference {P Q : Family σ X (X →L[ℝ] E)} (hv : BoundedCoeff l v)
    (hp : ∀ i ≤ n, (fun z => P z i - Q z i) =O[l] a) :
    (fun z => (Move.transfer P v ⋄ (Series.identity σ X X + derivative v)) z n -
              (Move.transfer Q v ⋄ (Series.identity σ X X + derivative v)) z n) =O[l] a := by
  have hd := bounded_add (bounded_constant (ContinuousLinearMap.id ℝ X)) (bounded_deriv hv)
  exact product_difference (ContinuousLinearMap.compL ℝ X X E) hd
    (fun i hi => transfer_difference hv (fun j hj => hp j (hj.trans hi)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag
end
