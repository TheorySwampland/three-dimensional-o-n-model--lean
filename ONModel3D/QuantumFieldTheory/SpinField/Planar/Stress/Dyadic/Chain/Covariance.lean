module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Chain.Orthogonal

/-! # Cubic covariance of the affine coefficients -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain

open QFTInfra.Foundation Matrix

variable {Q : Tensor}

theorem turn_center (Q : Tensor) (x y : Point 2) :
    center (Q *ᵥ x) (Q *ᵥ y) = Q *ᵥ center x y := by
  rw [center, center, mulVec_smul, mulVec_add]

theorem turn_moment (hQ : Qᵀ * Q = 1) (x m : Point 2) (p : Probe) :
    moment (Q *ᵥ m) (Q *ᵥ x) (turn Q p) = Q.det • (Q *ᵥ moment m x p) := by
  simp only [moment, turn, ← mulVec_sub, ortho_cross hQ, mulVec_add, smul_add]

theorem smul_moment (m x : Point 2) (p : Probe) (c : ℝ) :
    moment m x (c • p) = c • moment m x p := by
  simp only [moment, Prod.smul_fst, Prod.smul_snd, map_smul, LinearMap.smul_apply, smul_add]

theorem turn_pair (hQ : Qᵀ * Q = 1) (A : Tensor) (x y : Point 2) (p q : Probe) :
    pair (Q * A * Qᵀ) (Q *ᵥ x) (Q *ᵥ y) (turn Q p) (turn Q q) = pair A x y p q := by
  have h (a b : Point 2) :
      (Q *ᵥ a) ⨯₃ (Q.det • (Q *ᵥ b)) = Q *ᵥ (a ⨯₃ b) := by
    rw [map_smul, ortho_cross hQ, smul_smul, det_sq hQ, one_smul]
  dsimp only [pair]
  rw [turn_center, turn_moment hQ, turn_moment hQ, ← mulVec_sub, action_mul hQ,
    h, h]
  simp only [turn, ortho_dot hQ]

theorem smul_pair (A : Tensor) (x y : Point 2) (p q : Probe) (c d : ℝ) :
    pair A x y (c • p) (d • q) = (c * d) * pair A x y p q := by
  simp only [pair, Prod.smul_fst, smul_moment, map_smul, smul_dotProduct, dotProduct_smul,
    smul_eq_mul]
  ring

theorem turn_vertex (hQ : Qᵀ * Q = 1) (r w p q : Point 2) :
    vertex (Q.det • (Q *ᵥ r)) (Q.det • (Q *ᵥ w)) (Q *ᵥ p) (Q *ᵥ q) = vertex r w p q := by
  simp only [vertex, dotProduct_smul, ortho_dot hQ, smul_eq_mul]
  rw [mul_mul_mul_comm Q.det, mul_mul_mul_comm Q.det (q ⬝ᵥ w), det_sq hQ, one_mul, one_mul]

theorem smul_vertex (r w p q : Point 2) (a b c : ℝ) :
    vertex (a • r) w (b • p) (c • q) = (a * b * c) * vertex r w p q := by
  simp only [vertex, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  ring

theorem turn_edge (hQ : Qᵀ * Q = 1) (A : Tensor) (x : Fin 3 → Point 2)
    (p : Fin 3 → Probe) (u v t : Point 2) :
    edge (Q * A * Qᵀ) (fun i => Q *ᵥ x i) (turn Q ∘ p)
      (Q *ᵥ u) (Q *ᵥ v) (Q *ᵥ t) = edge A x p u v t := by
  dsimp only [edge, Function.comp_apply]
  rw [turn_center, ← mulVec_sub, ← mulVec_sub, ← mulVec_add, ← mulVec_smul,
    action_mul hQ, ← mulVec_sub, ortho_cross hQ, turn_moment hQ, turn_moment hQ,
    turn_moment hQ]
  simp only [turn, turn_vertex hQ]

theorem smul_edge (A : Tensor) (x : Fin 3 → Point 2) (p : Fin 3 → Probe)
    (u v t : Point 2) (c : Fin 3 → ℝ) :
    edge A x (fun i => c i • p i) u v t = (∏ i, c i) * edge A x p u v t := by
  simp only [edge, smul_moment, Prod.smul_fst, smul_vertex, Fin.prod_univ_three]
  ring

theorem turn_triangle (hQ : Qᵀ * Q = 1) (A : Tensor) (x : Fin 3 → Point 2)
    (p : Fin 3 → Probe) :
    triangle (Q * A * Qᵀ) (fun i => Q *ᵥ x i) (turn Q ∘ p) = triangle A x p := by
  simp only [triangle, turn_edge hQ]

theorem smul_triangle (A : Tensor) (x : Fin 3 → Point 2) (p : Fin 3 → Probe)
    (c : Fin 3 → ℝ) :
    triangle A x (fun i => c i • p i) = (∏ i, c i) * triangle A x p := by
  simp only [triangle, smul_edge, mul_add]

theorem weight_turn (n : ℕ) (A : Tensor) (x : Fin n → Point 2) (b : Fin n → Label)
    (π : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool) :
    let Q := cubeMatrix π s
    weight n A x b = (∏ i, sign π s (b i)) *
      weight n (Q * A * Qᵀ) (fun i => Q *ᵥ x i) (relabel π ∘ b) := by
  dsimp only
  have h := cube_ortho π s
  by_cases h₂ : n = 2
  · subst n
    rw [weight_two, weight_two, ← turn_pair h, turn_probe, turn_probe, smul_pair,
      Fin.prod_univ_two]
    rfl
  by_cases h₃ : n = 3
  · subst n
    rw [weight_three, weight_three, ← turn_triangle h]
    have he : turn (cubeMatrix π s) ∘ (probe ∘ b) =
        fun i => sign π s (b i) • (probe ∘ relabel π ∘ b) i :=
      funext fun i => turn_probe π s (b i)
    rw [he, smul_triangle _ _ _ (fun i => sign π s (b i))]
  rw [weight_zero h₂ h₃, weight_zero h₂ h₃, mul_zero]

theorem weight_cubic (n : ℕ) (A : Tensor) (x : Fin n → Point 2) (b : Fin n → Label)
    (π : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool) :
    let Q := cubeMatrix π s
    weight n (Q * A * Qᵀ) (fun i => Q *ᵥ x i) (relabel π ∘ b) =
      (∏ i, sign π s (b i)) * weight n A x b := by
  rw [weight_turn n A x b π s, ← mul_assoc, ← Finset.prod_mul_distrib]
  simp only [sign_sq, Finset.prod_const_one, one_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain
end
