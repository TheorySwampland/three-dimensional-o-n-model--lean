module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Chain.Polynomial

/-!
# Evaluation at an affine strain

The three-point flux defect vanishes because the affine field takes
the mean of its vertex values at the barycenter. The two surviving
coefficients agree with the finite-net reading in the local basis.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain

open QFTInfra.Foundation Matrix

def affineJet (A : Tensor) : Jet := fun x => translation (A *ᵥ x)

def affineFlux (A : Tensor) : Flux :=
  fun x y z => rigidFlux (translation (A *ᵥ centroid x y z)) x y z

theorem affine_mean (A : Tensor) (x y z : Point 2) :
    centroidMotion (affineJet A) x y z = translation (A *ᵥ centroid x y z) := by
  apply Prod.ext <;> simp [centroidMotion, affineJet, translation, centroid, mulVec_smul,
    mulVec_add]

theorem affine_delta (A : Tensor) (x y z : Point 2) :
    delta (affineJet A) x y z =
      translation (A *ᵥ ((1 / 6 : ℝ) • ((x - z) + (y - z)))) := by
  apply Prod.ext <;> simp [delta, affineJet, translation, mulVec_smul, mulVec_add, mulVec_sub]

theorem affine_difference (A : Tensor) (x y : Point 2) :
    affineJet A y - affineJet A x = translation (A *ᵥ (y - x)) := by
  apply Prod.ext <;> simp [affineJet, translation, mulVec_sub]

theorem arm_center (x y : Point 2) (p : Probe) :
    arm (center x y) p = (1 / 2 : ℝ) • (arm x p + arm y p) := by
  simp only [arm, center, map_smul, map_add]
  funext i
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.add_apply]
  ring

theorem first_translation (z a : Point 2) (p q : Probe) :
    first z (translation a) p q =
      (q.1 ⬝ᵥ (a ⨯₃ arm z p) - p.1 ⬝ᵥ (a ⨯₃ arm z q)) / 2 := by
  simp [first, translation, velocity]

theorem second_translation (x y a : Point 2) (p q r : Probe) :
    second x y (translation a) p q r =
      axial (center x y) (a ⨯₃ (y - x)) p q r := by
  simp [second, translation, velocity, angular, polar]

theorem two_affine (A : Tensor) (x y : Point 2) (b c : Label) :
    two (affineJet A) x y (globalProbe x b) (globalProbe y c) =
      pair A x y (probe b) (probe c) := by
  rw [two, affine_difference, first_translation, first_translation, pair]
  simp only [← arm_globalProbe, arm_center, map_smul, map_add, dotProduct_smul,
    dotProduct_add, smul_eq_mul]
  dsimp only [globalProbe]
  ring

theorem three_affine (A : Tensor) (x : Fin 3 → Point 2) (b : Fin 3 → Label) :
    three (affineJet A) (affineFlux A) (x 0) (x 1) (x 2)
      (globalProbe (x 0) (b 0)) (globalProbe (x 1) (b 1)) (globalProbe (x 2) (b 2)) =
      triangle A x (probe ∘ b) := by
  simp only [three, affine_mean, affineFlux, sub_self, zero_mul, add_zero,
    affine_delta, second_translation, axial, arm_globalProbe]
  rfl

theorem coefficient_affine (n : ℕ) (A : Tensor) (x : Fin n → Point 2)
    (b : Fin n → Label) :
    coefficient (affineJet A) (affineFlux A) n x b = weight n A x b := by
  by_cases h₂ : n = 2
  · subst n
    exact two_affine A _ _ _ _
  by_cases h₃ : n = 3
  · subst n
    exact three_affine A x b
  rw [weight_zero h₂ h₃]
  unfold coefficient
  split <;> first | contradiction | rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain
end
