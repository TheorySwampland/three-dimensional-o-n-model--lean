module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Chain.Boundary
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Chain.Superposition

/-! # Alternation of the two rigid-motion chains -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain

open QFTInfra.Foundation Matrix

theorem first_swap (z : Point 2) (X : Motion) (p q : Probe) :
    first z X q p = -first z X p q := by
  rw [first, first, ← cross_anticomm (arm z p) (arm z q), dotProduct_neg]
  ring

theorem volume_swap (p q r : Probe) : triVolume q p r = -triVolume p q r := by
  rw [triVolume, triVolume, triple_product_permutation p.1 q.1 r.1,
    ← cross_anticomm r.1 p.1, dotProduct_neg]

theorem volume_cycle (p q r : Probe) : triVolume q r p = triVolume p q r :=
  (triple_product_permutation _ _ _).symm

theorem angular_swap (m u b : Point 2) (p q r : Probe) :
    angular m u b q p r = -angular m u b p q r := by
  unfold angular
  rw [← cross_anticomm (arm m p) (arm m q), ← cross_anticomm (arm m q) (arm m r),
    ← cross_anticomm (arm m r) (arm m p)]
  simp only [neg_dotProduct]
  ring

theorem axial_swap (m w : Point 2) (p q r : Probe) :
    axial m w q p r = -axial m w p q r := by
  unfold axial vertex
  ring

theorem second_swap (x y : Point 2) (X : Motion) (p q r : Probe) :
    second x y X q p r = -second x y X p q r := by
  dsimp only [second]
  rw [angular_swap _ _ _ p q r, axial_swap _ _ p q r, volume_swap p q r]
  ring

theorem second_cycle_probe (x y : Point 2) (X : Motion) (p q r : Probe) :
    second x y X q r p = second x y X p q r := by
  dsimp only [second, angular, axial]
  rw [volume_cycle p q r]
  ring

theorem polar_neg (u b p : Point 2) : polar (-u) b p = -polar u b p := by
  simp only [polar, neg_dotProduct, neg_neg, smul_neg, neg_smul]
  module

theorem second_reverse (x y : Point 2) (X : Motion) (p q r : Probe) :
    second y x X p q r = -second x y X p q r := by
  have hm : center y x = center x y := by rw [center, center, add_comm y x]
  dsimp only [second]
  rw [hm, ← neg_sub y x]
  simp only [angular, axial, vertex, polar_neg, neg_dotProduct, dotProduct_neg, map_neg]
  ring

theorem first_sub (z : Point 2) (X Y : Motion) (p q : Probe) :
    first z (X - Y) p q = first z X p q - first z Y p q := by
  rw [eq_sub_iff_add_eq, ← first_add, sub_add_cancel]

theorem second_sub (x y : Point 2) (X Y : Motion) (p q r : Probe) :
    second x y (X - Y) p q r = second x y X p q r - second x y Y p q r := by
  rw [eq_sub_iff_add_eq, ← second_add, sub_add_cancel]

theorem first_smul (z : Point 2) (c : ℝ) (X : Motion) (p q : Probe) :
    first z (c • X) p q = c * first z X p q := by
  simp only [first, velocity, Prod.smul_fst, Prod.smul_snd, map_smul, ← smul_add,
    smul_dotProduct, LinearMap.smul_apply, dotProduct_smul, smul_eq_mul]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain
end
