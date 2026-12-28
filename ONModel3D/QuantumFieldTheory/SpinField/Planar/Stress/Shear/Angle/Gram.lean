module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Angle.Linear

/-! Differentiating each side of the translation Gram identity in
both angular variables gives the same relation on the test vectors.
The skew relation for rotations follows by interchanging the points. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Angle

open QFTInfra.Foundation QFTInfra.CFT Stress.Geometry
open Real Filter Matrix
open scoped Topology RealInnerProductSpace ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {U D : Point 2 → E} {P K : Fin 3 → Point 2 → E}

/-- Pointwise translation Gram relation on a sphere of fixed width.
The operators have already acted on the undifferentiated diameters. -/
structure Gram (U D : Point 2 → E) (P K : Fin 3 → Point 2 → E) : Prop where
  regular : Regular U
  scale : Regular D
  translate : ∀ i, Regular (P i)
  special : ∀ i, Regular (K i)
  relation : ∀ (i j : Fin 3) (x y : Point 2), radius x = 1 → radius y = 1 →
    ⟪P i x, P j y⟫ = rhs i j ⟪K j x, K i y⟫ ⟪U x, D y⟫ ⟪U x, twist i j U y⟫

theorem Gram.skew (hg : Gram U D P K) : Skew U := by
  intro i j x y hx hy
  by_cases hij : i = j
  · subst j
    simp [twist_zero]
  have h₁ := hg.relation i j y x hy hx
  have h₂ := hg.relation j i x y hx hy
  simp only [rhs, hij, Ne.symm hij, ↓reduceIte] at h₁ h₂
  rw [real_inner_comm (P i y), real_inner_comm (K j y)] at h₂
  rw [real_inner_comm (U y)]
  linarith only [h₁, h₂]

theorem Gram.left (hg : Gram U D P K) (i j k : Fin 3) (y : Point 2) (hy : radius y = 1) :
    ⟪test (P i) k, P j y⟫ = rhs i j ⟪test (K j) k, K i y⟫
      ⟪test U k, D y⟫ ⟪test U k, twist i j U y⟫ := by
  have he := test_congr (F := fun x => ⟪P i x, P j y⟫)
    (J := fun x => rhs i j ⟪K j x, K i y⟫ ⟪U x, D y⟫ ⟪U x, twist i j U y⟫)
    (fun x hx => hg.relation i j x y hx hy) k
  rw [test_inner_left (hg.translate i), test_rhs i j k ((hg.special j).inner_left _)
    (hg.regular.inner_left _) (hg.regular.inner_left _), test_inner_left (hg.special j),
    test_inner_left hg.regular, test_inner_left hg.regular] at he
  exact he

theorem Gram.tested (hg : Gram U D P K) (i j k l : Fin 3) :
    ⟪test (P i) k, test (P j) l⟫ = rhs i j ⟪test (K j) k, test (K i) l⟫
      ⟪test U k, test D l⟫ ⟪test U k, test (twist i j U) l⟫ := by
  have he := test_congr (F := fun y => ⟪test (P i) k, P j y⟫)
    (J := fun y => rhs i j ⟪test (K j) k, K i y⟫
      ⟪test U k, D y⟫ ⟪test U k, twist i j U y⟫)
    (hg.left i j k) l
  rw [test_inner_right (hg.translate j), test_rhs i j l ((hg.special i).inner_right _)
    (hg.scale.inner_right _) ((hg.regular.twist i j).inner_right _), test_inner_right (hg.special i),
    test_inner_right hg.scale, test_inner_right (hg.regular.twist i j)] at he
  exact he

theorem Gram.tested_symm (hg : Gram U D P K) (i j : Fin 3) :
    ⟪test U j, test (twist j i U) i⟫ = ⟪test U i, test (twist i j U) j⟫ := by
  by_cases hij : i = j
  · subst j
    rfl
  have h₁ := hg.tested i j i j
  have h₂ := hg.tested j i j i
  simp only [rhs, hij, Ne.symm hij, ↓reduceIte] at h₁ h₂
  rw [real_inner_comm (test (P i) i), real_inner_comm (test (K j) i)] at h₂
  linarith only [h₁, h₂]

theorem Gram.angular (hg : Gram U D P K) (hi : Isotropic U) :
    rotationSum U = 3 * mass (test U) + 8 / 9 * deficit U :=
  rotation_identity hg.regular hi hg.skew hg.tested_symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Angle
end
