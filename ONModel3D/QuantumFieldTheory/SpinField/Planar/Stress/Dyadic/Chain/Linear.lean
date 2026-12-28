module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Chain.Definition

/-!
# Dependence on the strain and the choice of origin

Only differences of sensor positions enter the affine coefficients.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain

open QFTInfra.Foundation Matrix

private theorem pair_add (A B : Tensor) (x y : Point 2) (p q : Probe) :
    pair (A + B) x y p q = pair A x y p q + pair B x y p q := by
  simp only [pair, add_mulVec, map_add, LinearMap.add_apply, dotProduct_add]
  ring

private theorem vertex_add (r w v p q : Point 2) :
    vertex r (w + v) p q = vertex r w p q + vertex r v p q := by
  simp only [vertex, dotProduct_add]
  ring

private theorem edge_add (A B : Tensor) (x : Fin 3 → Point 2) (p : Fin 3 → Probe)
    (u v t : Point 2) :
    edge (A + B) x p u v t = edge A x p u v t + edge B x p u v t := by
  simp only [edge, add_mulVec, map_add, LinearMap.add_apply, vertex_add]
  ring

theorem weight_add (n : ℕ) (A B : Tensor) (x : Fin n → Point 2) (b : Fin n → Label) :
    weight n (A + B) x b = weight n A x b + weight n B x b := by
  by_cases h₂ : n = 2
  · subst n
    exact pair_add _ _ _ _ _ _
  by_cases h₃ : n = 3
  · subst n
    simp only [weight_three, triangle, edge_add]
    ring
  simp only [weight_zero h₂ h₃, zero_add]

private theorem pair_smul (A : Tensor) (d : ℝ) (x y : Point 2) (p q : Probe) :
    pair (d • A) x y p q = d * pair A x y p q := by
  simp only [pair, smul_mulVec, map_smul, LinearMap.smul_apply, dotProduct_smul, smul_eq_mul]
  ring

private theorem vertex_smul (r w p q : Point 2) (d : ℝ) :
    vertex r (d • w) p q = d * vertex r w p q := by
  simp only [vertex, dotProduct_smul, smul_eq_mul]
  ring

private theorem edge_smul (A : Tensor) (d : ℝ) (x : Fin 3 → Point 2) (p : Fin 3 → Probe)
    (u v t : Point 2) :
    edge (d • A) x p u v t = d * edge A x p u v t := by
  simp only [edge, smul_mulVec, map_smul, LinearMap.smul_apply, vertex_smul]
  ring

theorem weight_smul (n : ℕ) (A : Tensor) (d : ℝ) (x : Fin n → Point 2) (b : Fin n → Label) :
    weight n (d • A) x b = d * weight n A x b := by
  by_cases h₂ : n = 2
  · subst n
    exact pair_smul _ _ _ _ _ _
  by_cases h₃ : n = 3
  · subst n
    simp only [weight_three, triangle, edge_smul, mul_add]
  simp only [weight_zero h₂ h₃, mul_zero]

def strainMap (n : ℕ) (x : Fin n → Point 2) (b : Fin n → Label) : Tensor →ₗ[ℝ] ℝ where
  toFun A := weight n A x b
  map_add' A B := weight_add n A B x b
  map_smul' d A := weight_smul n A d x b

theorem center_translate (u v a : Point 2) : center (u + a) (v + a) = center u v + a := by
  funext i
  simp only [center, Pi.smul_apply, smul_eq_mul, Pi.add_apply]
  ring

theorem moment_translate (m x a : Point 2) (p : Probe) :
    moment (m + a) (x + a) p = moment m x p := by
  simp only [moment, add_sub_add_right_eq_sub]

private theorem edge_translate (A : Tensor) (x : Fin 3 → Point 2) (p : Fin 3 → Probe)
    (u v t a : Point 2) :
    edge A (fun i => x i + a) p (u + a) (v + a) (t + a) = edge A x p u v t := by
  simp only [edge, center_translate, moment_translate, add_sub_add_right_eq_sub]

theorem weight_translate (n : ℕ) (A : Tensor) (x : Fin n → Point 2) (b : Fin n → Label)
    (a : Point 2) : weight n A (fun i => x i + a) b = weight n A x b := by
  by_cases h₂ : n = 2
  · subst n
    simp only [weight_two, pair, center_translate, moment_translate, add_sub_add_right_eq_sub]
  by_cases h₃ : n = 3
  · subst n
    simp only [weight_three, triangle, edge_translate]
  simp only [weight_zero h₂ h₃]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain
end
