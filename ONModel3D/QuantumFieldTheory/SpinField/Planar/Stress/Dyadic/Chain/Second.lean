module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Chain.First

/-!
# Components of a three-chain after a change of origin

The two-rotation contribution is linear in the edge displacement.
The one-rotation contribution is an endpoint difference.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain

open QFTInfra.Foundation Matrix

theorem polar_symm (u b p q : Point 2) :
    p ⬝ᵥ polar u b q = q ⬝ᵥ polar u b p := by
  simp only [polar, dotProduct_sub, dotProduct_smul, dotProduct_add, smul_eq_mul]
  rw [dotProduct_comm p q, dotProduct_comm p u, dotProduct_comm p b,
    dotProduct_comm q b, dotProduct_comm q u]
  ring

theorem volume_expansion (p q r m : Point 2) :
    (m ⬝ᵥ (p ⨯₃ q)) • r + (m ⬝ᵥ (q ⨯₃ r)) • p +
      (m ⬝ᵥ (r ⨯₃ p)) • q = (p ⬝ᵥ (q ⨯₃ r)) • m := by
  funext i
  fin_cases i <;> simp [cross_apply, dotProduct, Fin.sum_univ_three] <;> ring

private theorem one_angle (m u b a p q : Point 2) :
    (a ⨯₃ (m ⨯₃ p)) ⬝ᵥ polar u b q +
    ((m ⨯₃ q) ⨯₃ a) ⬝ᵥ polar u b p =
      -vertex a (polar u b m) p q := by
  simp only [cross_cross_eq_smul_sub_smul', cross_cross_eq_smul_sub_smul, sub_dotProduct,
    smul_dotProduct, smul_eq_mul, vertex]
  rw [polar_symm u b m q, polar_symm u b m p, polar_symm u b p q, dotProduct_comm m a,
    dotProduct_comm a p]
  ring

private theorem zero_angle (m u b p q r : Point 2) :
    ((m ⨯₃ p) ⨯₃ (m ⨯₃ q)) ⬝ᵥ polar u b r +
    ((m ⨯₃ q) ⨯₃ (m ⨯₃ r)) ⬝ᵥ polar u b p +
    ((m ⨯₃ r) ⨯₃ (m ⨯₃ p)) ⬝ᵥ polar u b q =
      (m ⬝ᵥ polar u b m) * (p ⬝ᵥ (q ⨯₃ r)) := by
  have h (x y : Point 2) : (m ⨯₃ x) ⨯₃ (m ⨯₃ y) = (m ⬝ᵥ (x ⨯₃ y)) • m := by
    rw [cross_cross_eq_smul_sub_smul', dotProduct_comm _ y,
      triple_product_permutation y m x, dot_self_cross, zero_smul, sub_zero]
  have ht := congrArg (fun v : Point 2 => v ⬝ᵥ polar u b m) (volume_expansion p q r m)
  simp only [add_dotProduct, smul_dotProduct, smul_eq_mul] at ht
  simp only [h, smul_dotProduct, smul_eq_mul]
  rw [polar_symm u b m r, polar_symm u b m p, polar_symm u b m q, ht, mul_comm]

theorem angular_shift (m u b : Point 2) (p q r : Probe) :
    angular m u b p q r = angular 0 u b p q r - 4 * axial 0 (polar u b m) p q r +
      (m ⬝ᵥ polar u b m) * triVolume p q r := by
  have ha (x : Probe) : arm 0 x = x.2 := by simp [arm]
  simp only [angular, axial, ha, arm_eq m, map_add, LinearMap.add_apply, add_dotProduct,
    triVolume]
  linear_combination one_angle m u b p.2 q.1 r.1 + one_angle m u b q.2 r.1 p.1 +
    one_angle m u b r.2 p.1 q.1 + zero_angle m u b p.1 q.1 r.1

private theorem axial_zero_angle (m w p q r : Point 2) :
    vertex (m ⨯₃ p) w q r + vertex (m ⨯₃ q) w r p +
      vertex (m ⨯₃ r) w p q = -2 * (m ⬝ᵥ w) * (p ⬝ᵥ (q ⨯₃ r)) := by
  have he := congrArg (fun v : Point 2 => v ⬝ᵥ w) (volume_expansion p q r m)
  simp only [add_dotProduct, smul_dotProduct, smul_eq_mul] at he
  have h (a b : Point 2) : b ⬝ᵥ (m ⨯₃ a) = m ⬝ᵥ (a ⨯₃ b) :=
    triple_product_permutation _ _ _
  simp only [vertex, h]
  rw [← cross_anticomm r p, ← cross_anticomm p q, ← cross_anticomm q r,
    dotProduct_neg, dotProduct_neg, dotProduct_neg]
  linear_combination -2 * he

private theorem vertex_split (a p m w q r : Point 2) :
    vertex (a + m ⨯₃ p) w q r = vertex a w q r + vertex (m ⨯₃ p) w q r := by
  simp only [vertex, dotProduct_add]
  ring

theorem axial_shift (m w : Point 2) (p q r : Probe) :
    axial m w p q r = axial 0 w p q r -
      (m ⬝ᵥ w) / 2 * triVolume p q r := by
  have ha (x : Probe) : arm 0 x = x.2 := by simp [arm]
  simp only [axial, ha, arm_eq m, vertex_split, triVolume]
  linear_combination axial_zero_angle m w p.1 q.1 r.1 / 4

private theorem axial_combine (w a : Point 2) (p q r : Probe) :
    axial 0 w p q r - 4 * axial 0 a p q r = axial 0 (w - (4 : ℝ) • a) p q r := by
  simp only [axial, vertex, dotProduct_sub, dotProduct_smul, smul_eq_mul]
  ring

private theorem drift_difference (x y : Point 2) (X : Motion) :
    let m := center x y
    let u := y - x
    velocity X m ⨯₃ u - (4 : ℝ) • polar u X.2 m =
      (2 : ℝ) • (drift X y - drift X x) := by
  dsimp only [velocity, polar, drift]
  rw [map_add, LinearMap.add_apply, cross_cross_eq_smul_sub_smul]
  simp only [center, map_sub, dotProduct_sub, sub_dotProduct, dotProduct_smul,
    smul_dotProduct, dotProduct_add, add_dotProduct, smul_eq_mul]
  rw [dotProduct_comm x y, dotProduct_comm x X.2, dotProduct_comm y X.2]
  funext i
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

private theorem drift_scalar (m u : Point 2) (X : Motion) :
    m ⬝ᵥ polar u X.2 m - (m ⬝ᵥ (velocity X m ⨯₃ u)) / 2 =
      (X.1 ⬝ᵥ (m ⨯₃ u)) / 2 - (X.2 ⬝ᵥ m) * (m ⬝ᵥ u) := by
  simp only [velocity, polar, map_add, LinearMap.add_apply, dotProduct_add, dotProduct_sub,
    cross_cross_eq_smul_sub_smul, dotProduct_smul, smul_eq_mul]
  rw [dotProduct_comm m X.2, dotProduct_comm u m, dotProduct_comm u X.2,
    triple_product_permutation m X.1 u, ← cross_anticomm m u, dotProduct_neg]
  ring

def correction (x y : Point 2) (X : Motion) : ℝ :=
  let u := y - x
  let m := center x y
  X.1 ⬝ᵥ (m ⨯₃ u) / 2 - (X.2 ⬝ᵥ m) * (m ⬝ᵥ u) -
    (u ⬝ᵥ u) * (u ⬝ᵥ X.2) / 12

theorem second_frame (x y : Point 2) (X : Motion) (p q r : Probe) :
    second x y X p q r = angular 0 (y - x) X.2 p q r +
      axial 0 ((2 : ℝ) • (drift X y - drift X x)) p q r +
      correction x y X * triVolume p q r := by
  dsimp only [second, correction]
  rw [axial_shift, angular_shift, ← drift_difference x y X, ← axial_combine]
  have hs := drift_scalar (center x y) (y - x) X
  linear_combination triVolume p q r * hs

theorem correction_cycle (x y z : Point 2) (X : Motion) :
    correction y z X - correction x z X + correction x y X = rigidFlux X x y z := by
  rw [rigidFlux, velocity, add_dotProduct, cross_dot_cross]
  simp only [correction, center, centroid, map_smul, LinearMap.smul_apply,
    map_sub, LinearMap.sub_apply, map_add, LinearMap.add_apply, cross_self, dotProduct_zero,
    dotProduct_smul, smul_dotProduct, dotProduct_add, add_dotProduct, dotProduct_sub,
    sub_dotProduct, smul_eq_mul]
  rw [← cross_anticomm y z, ← cross_anticomm x z, ← cross_anticomm x y]
  simp only [dotProduct_neg, dotProduct_comm]
  ring

theorem second_cycle (x y z : Point 2) (X : Motion) (p q r : Probe) :
    second y z X p q r - second x z X p q r + second x y X p q r =
      rigidFlux X x y z * triVolume p q r := by
  rw [second_frame, second_frame, second_frame, ← correction_cycle]
  simp only [angular, polar, axial, vertex, dotProduct_add, dotProduct_smul, dotProduct_sub,
    sub_dotProduct, smul_eq_mul]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain
end
