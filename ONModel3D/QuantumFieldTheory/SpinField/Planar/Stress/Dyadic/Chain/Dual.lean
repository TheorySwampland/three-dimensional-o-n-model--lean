module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Chain.Primitive

/-!
# Expansion of the chains in a fixed orthonormal frame

The change of basis is made on the location velocities, and hence on
their covectors. Differential operators never act on these entries.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain

open QFTInfra.Foundation Matrix

theorem basis_sum (p : Probe) : ∑ b : Label, value p (probe b) • probe b = p := by
  rw [Fintype.sum_prod_type, Fin.sum_univ_two]
  apply Prod.ext <;> funext i <;>
    simp [Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, probe, value, dotProduct_single,
      Pi.single_apply, mul_ite]

def firstLinear (x : Point 2) (X : Motion) (q : Probe) : Probe →ₗ[ℝ] ℝ where
  toFun p := first x X p q
  map_add' p r := by
    simp only [first, arm, Prod.fst_add, Prod.snd_add, map_add, LinearMap.add_apply,
      dotProduct_add, add_dotProduct, add_sub_add_comm]
    ring
  map_smul' c p := by
    simp only [first, arm, Prod.smul_fst, Prod.smul_snd, map_smul, LinearMap.smul_apply,
      dotProduct_smul, smul_dotProduct, smul_eq_mul, ← smul_sub, RingHom.id_apply]
    ring

def volumeLinear (q r : Probe) : Probe →ₗ[ℝ] ℝ where
  toFun p := triVolume p q r
  map_add' p t := by simp only [triVolume, Prod.fst_add, add_dotProduct]
  map_smul' c p := by simp only [triVolume, Prod.smul_fst, smul_dotProduct, RingHom.id_apply]

def secondLinear (x y : Point 2) (X : Motion) (q r : Probe) : Probe →ₗ[ℝ] ℝ where
  toFun p := second x y X p q r
  map_add' p t := by
    simp only [second_frame, angular, axial, arm_zero, vertex, triVolume, polar, Prod.fst_add,
      Prod.snd_add, map_add, LinearMap.add_apply, dotProduct_add, add_dotProduct,
      dotProduct_smul, dotProduct_sub, smul_eq_mul]
    ring
  map_smul' c p := by
    simp only [second_frame, angular, axial, arm_zero, vertex, triVolume, polar, Prod.smul_fst,
      Prod.smul_snd, map_smul, LinearMap.smul_apply, smul_dotProduct, dotProduct_smul,
      dotProduct_sub, dotProduct_add, smul_eq_mul, RingHom.id_apply]
    ring

def edgeLinear (J : Jet) (H : Potential) (x y : Point 2) (q r : Probe) :
    Probe →ₗ[ℝ] ℝ :=
  secondLinear x y (meanPair J x y) q r - H x y • volumeLinear q r

theorem expansion (L : Probe →ₗ[ℝ] ℝ) (p : Probe) :
    L p = ∑ a, value p (probe a) * L (probe a) := by
  conv_lhs => rw [← basis_sum p]
  rw [map_sum]
  simp only [map_smul, smul_eq_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain
end
