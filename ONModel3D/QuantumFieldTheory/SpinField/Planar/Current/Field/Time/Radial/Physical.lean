module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Radial

/-! Keep the original coupling and field fixed and evaluate at
the square roots of the remaining radii. The angular partition has
no radial prefactor. Both the shell and the line carry exactly the
same product of the square roots. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Radial

open NonGaussian StatisticalMechanics Stiffness
open FixedCenter.Four
open Exchange (partition matrix vector)
open Trail (Radius full lift)

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
  (g : NonGaussian.Bridge.Graph I E) {f : I → ℝ} (hf : 0 ≤ f) (q : Radius I)

/-- The coupling and field do not depend on the remaining radii. -/
theorem physical :
    let J := fun x y => 2*g.jump x y
    let H : I → SpinSpace 2 := fun x => EuclideanSpace.single (0 : Fin 2) (f x)
    let r := fun x => Real.sqrt (q.val x)
    Predict.total J H 1 r = partition g hf 1 q ∧
    Wick.mass J H 1 r = (∏ x, r x) * partition g hf 1 q ∧
    ∀ x i, 2 * Wick.through J H 1 x i r =
      (∏ y, r y) * Trail.line g x i (partition g hf 1) q := by
  intro J H r
  have hJ : matrix g full = J := by
    funext x y
    simp [matrix,full,J]
  have hH : vector f full 1 = H := by
    funext x
    simp [vector,full,H]
    rfl
  have hr : 0 ≤ r := fun _ => Real.sqrt_nonneg _
  have hu : r ≤ 1 := by
    intro x
    exact Real.sqrt_le_one.mpr (q.property.2 x)
  have hs : square full r = q.val := by
    funext x
    rw [square,show (full : Radius I).val x = 1 from rfl,one_mul]
    exact Real.sq_sqrt (q.property.1 x)
  have hd : Predict.radius 2 r = ∏ x, r x := by
    apply Finset.prod_congr rfl
    intro x _
    change |r x| ^ (2-1:ℕ) = r x
    rw [abs_of_nonneg (hr x),pow_one]
  have ht := total g hf full zero_le_one r
  rw [hJ,hH,hs] at ht
  refine ⟨ht,?_,?_⟩
  · rw [Wick.mass,Predict.shell,hd,ht]
    rfl
  intro x i
  have he := residual g hf full zero_le_one x i r hr hu
  rw [hJ,hH,hs,hd,Trail.lift_apply _ q.property.1 q.property.2] at he
  simpa only [full,Pi.one_apply,Real.sqrt_one,mul_one] using he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Radial
