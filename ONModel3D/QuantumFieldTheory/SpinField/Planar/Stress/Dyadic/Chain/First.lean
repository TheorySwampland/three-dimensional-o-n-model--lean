module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Chain.Polynomial

/-!
# Translation of the two-chain to a fixed frame

Its dependence on the center has a linear mixed part and a quadratic
pure translation part. Keeping these parts separate lets one take the
edge difference without expanding the chain in sensor coordinates.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain

open QFTInfra.Foundation Matrix

theorem arm_eq (z : Point 2) (p : Probe) : arm z p = p.2 + z ⨯₃ p.1 := by
  rw [arm, sub_eq_add_neg, cross_anticomm]

def blend (u b p : Point 2) : Point 2 :=
  (b ⬝ᵥ u) • p - (1 / 2 : ℝ) • ((b ⬝ᵥ p) • u + (u ⬝ᵥ p) • b)

def drift (X : Motion) (z : Point 2) : Point 2 :=
  (1 / 2 : ℝ) • ((X.2 ⬝ᵥ z) • z + (z ⬝ᵥ z) • X.2 + X.1 ⨯₃ z)

private theorem mixed (b z a p : Point 2) :
    b ⬝ᵥ (a ⨯₃ (z ⨯₃ p)) + p ⬝ᵥ ((z ⨯₃ b) ⨯₃ a) / 2 = a ⬝ᵥ blend z b p := by
  simp only [blend, cross_cross_eq_smul_sub_smul', cross_cross_eq_smul_sub_smul,
    dotProduct_sub, dotProduct_add, dotProduct_smul, smul_eq_mul]
  rw [dotProduct_comm p b, dotProduct_comm p z, dotProduct_comm z a, dotProduct_comm b a]
  ring

private theorem pure_rotation (z p q : Point 2) :
    (z ⨯₃ p) ⨯₃ (z ⨯₃ q) = (z ⬝ᵥ (p ⨯₃ q)) • z := by
  rw [cross_cross_eq_smul_sub_smul', dotProduct_comm _ q,
    triple_product_permutation q z p, dot_self_cross, zero_smul, sub_zero]

private theorem pure_translation (w z p q : Point 2) :
    q ⬝ᵥ (w ⨯₃ (z ⨯₃ p)) - p ⬝ᵥ (w ⨯₃ (z ⨯₃ q)) =
      (w ⨯₃ z) ⬝ᵥ (p ⨯₃ q) := by
  simp only [cross_cross_eq_smul_sub_smul', dotProduct_sub, dotProduct_smul,
    smul_eq_mul, cross_dot_cross]
  rw [dotProduct_comm q p, dotProduct_comm q z, dotProduct_comm p z]
  ring

private theorem drift_eq (X : Motion) (z : Point 2) :
    drift X z = (X.2 ⬝ᵥ z) • z + (1 / 2 : ℝ) • (velocity X z ⨯₃ z) := by
  simp only [drift, velocity, map_add, LinearMap.add_apply, cross_cross_eq_smul_sub_smul]
  funext i
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem first_frame (z : Point 2) (X : Motion) (p q : Probe) :
    first z X p q = first 0 X p q +
      (p.2 ⬝ᵥ blend z X.2 q.1 - q.2 ⬝ᵥ blend z X.2 p.1) +
      drift X z ⬝ᵥ (p.1 ⨯₃ q.1) := by
  have hs (a s : Point 2) : X.2 ⬝ᵥ (a ⨯₃ (z ⨯₃ s)) +
      s ⬝ᵥ (velocity X z ⨯₃ a) / 2 =
      a ⬝ᵥ blend z X.2 s + s ⬝ᵥ (X.1 ⨯₃ a) / 2 := by
    simp only [velocity, map_add, LinearMap.add_apply, dotProduct_add]
    linear_combination mixed X.2 z a s
  rw [first, first, arm_eq, arm_eq, arm, arm, map_zero, map_zero, sub_zero, sub_zero,
    drift_eq]
  have hz : velocity X 0 = X.1 := by simp [velocity]
  rw [hz]
  simp only [map_add, LinearMap.add_apply, pure_rotation,
    add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  rw [← cross_anticomm q.2 (z ⨯₃ p.1), dotProduct_neg]
  linear_combination hs p.2 q.1 - hs q.2 p.1 +
    pure_translation (velocity X z) z p.1 q.1 / 2

theorem first_diff (x y : Point 2) (X : Motion) (p q : Probe) :
    first y X p q - first x X p q =
      (p.2 ⬝ᵥ blend (y - x) X.2 q.1 - q.2 ⬝ᵥ blend (y - x) X.2 p.1) +
      (drift X y - drift X x) ⬝ᵥ (p.1 ⨯₃ q.1) := by
  rw [first_frame y, first_frame x]
  simp only [blend, dotProduct_sub, sub_dotProduct, dotProduct_add, dotProduct_smul, smul_eq_mul]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain
end
