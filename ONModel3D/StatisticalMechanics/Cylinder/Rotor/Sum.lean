module

public import ONModel3D.StatisticalMechanics.Cylinder.Rotor.Stabilizer
public import ONModel3D.StatisticalMechanics.Cylinder.Rotor.Differential

/-! On vectors with bounded stabilizer derivatives, the sum of the
scaled generator squares acts by the negative Casimir divided by
the width, up to an error of order inverse width. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Rotor

open Finset Filter MeasureTheory ProbabilityTheory
open scoped Topology InnerProductSpace

variable {N d L : ℕ+} {R : Action N d} {r : ℕ} {ρ c C B ε : ℝ}

open scoped NNReal

variable {v : ℝ≥0} {K t : ℝ}

theorem root_sum {E : Type} [AddCommMonoid E] (f : Fin N → E) :
    ∑ i, f i = f 0 + ∑ i ∈ Ioi (0 : Fin N), f i := by
  have he : (univ : Finset (Fin N)).erase 0 = Ioi 0 := by
    ext i; simp [Fin.pos_iff_ne_zero]
  rw [← he, add_sum_erase _ _ (mem_univ _)]

theorem axis_sum {E : Type} [AddCommMonoid E] (f : Fin N → E) :
    ((order N).map fun j => f j.val).sum = ∑ j ∈ Ioi (0 : Fin N), f j := by
  have he : (order N).toFinset = univ := by ext j; simp [order_mem]
  rw [← List.sum_toFinset _ (order_nodup N), he]
  exact (sum_subtype _ (fun _ => mem_Ioi) f).symm

theorem Y_square (hR : IsType R) (L : ℕ+) (i j : Fin N) (x : Carrier d) :
    (Y hR L i j ^ 2) x = (L.val:ℝ)⁻¹ • Casimir.D hR i j (Casimir.D hR i j x) := by
  rw [sq, mul_apply_eq_comp, Y_apply, Y_apply, LinearMap.map_smul_of_tower,
    smul_smul, ← mul_inv, ← sq, Real.sq_sqrt (width_pos L).le]

theorem square_apply (hR : IsType R) (L : ℕ+) (x : Carrier d) :
    squareSum hR L (order N) x =
      (L.val:ℝ)⁻¹ • ∑ j ∈ Ioi (0 : Fin N), Casimir.D hR 0 j (Casimir.D hR 0 j x) := by
  rw [squareSum, bind_pure_comp (fun j : Axis N => j.val), List.map_eq_map, List.map_map,
    Function.comp_def]
  rw [axis_sum (fun j => Y hR L 0 j ^ 2), _root_.sum_apply, smul_sum]
  exact sum_congr rfl fun j _ => Y_square _ _ _ _ _

theorem stable_error {hR : IsType R} (hc : HasCasimir R c) (L : ℕ+)
    {x : Carrier d} (hx : Stable hR C x) :
    ‖squareSum hR L (order N) x + (c / L.val) • x‖ ≤ C / L.val * ‖x‖ := by
  have he := Casimir.equation hR hc x
  rw [root_sum, Complex.coe_smul] at he
  rw [square_apply, div_eq_inv_mul, mul_smul, ← smul_add, ← he,
    ← sub_eq_add_neg, sub_add_cancel_left, smul_neg, norm_neg, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr (width_pos L)), div_eq_inv_mul, mul_assoc]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_) (by positivity)
  exact (sum_le_sum fun _ _ => norm_sum_le _ _).trans hx

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Rotor
end
