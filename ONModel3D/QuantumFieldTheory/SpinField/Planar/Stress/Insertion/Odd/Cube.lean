module
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Axis
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Mirror
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Center
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Contact.Spin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Band
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Plane

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Filter MeasureTheory
open scoped Topology ContDiff InnerProductSpace

namespace Insertion.Radial.Mirror

/-! Cubic characters needed for the angular spin-two criterion.
Spatial actions are recorded simultaneously on the lattice and its
physical realization, with the same sign on the local insertion. -/
open NonGaussian Fixed Fixed.Construction
open Fixed.Construction.ContactGrid
open QFTInfra.Lattice.MaximalCorrelation (signedPermutation)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
    {m : ℕ} {X : Observable} {c : Part} {Q : Tensor} {k : ℝ}

structure Character (c : Part) (Q : Tensor) (k : ℝ) : Prop where
  action : ∃ (e : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool),
    (∀ a x, position a (signedPermutation e (direction ∘ s) x) = Q.mulVec (position a x)) ∧
    ∀ X, Admissible c X → ∀ σ, X (σ ∘ signedPermutation e (direction ∘ s)) = k * X σ
  square : k^2 = 1

def halfSign : Part → ℝ
  | .diagonal => 1
  | .shear => -1

theorem character_inversion (c : Part) : Character c (-1) 1 := by
  refine ⟨⟨Equiv.refl _,fun _ => false,?_,?_⟩,by norm_num⟩
  · intro a x
    rw [Matrix.neg_mulVec,Matrix.one_mulVec]
    funext i
    simp [position,signedPermutation,direction]
  intro X hX σ
  have he : signedPermutation (Equiv.refl _) (direction ∘ fun _ => false) = Neg.neg := by
    funext x i
    simp [signedPermutation,direction]
  rw [he,one_mul]
  exact hX.inversion σ

open Real

theorem character_halfLeft (c : Part) :
    Character c (planeFrame 0 2 π) (halfSign c) := by
  refine ⟨⟨Equiv.refl _,![false,true,false],?_,?_⟩,by cases c <;> norm_num [halfSign]⟩
  · intro a x
    rw [plane_mulVec]
    funext i
    fin_cases i <;> norm_num [plane,axis,Pi.single_apply,position,signedPermutation,direction]
      <;> ring
  intro X hX σ
  rw [hX.sign_character]
  cases c <;> norm_num [halfSign,direction]

theorem character_halfRight (c : Part) :
    Character c (planeFrame 1 2 π) (halfSign c) := by
  refine ⟨⟨Equiv.refl _,![true,false,false],?_,?_⟩,by cases c <;> norm_num [halfSign]⟩
  · intro a x
    rw [plane_mulVec]
    funext i
    fin_cases i <;> norm_num [plane,axis,Pi.single_apply,position,signedPermutation,direction]
      <;> ring
  intro X hX σ
  rw [hX.sign_character]
  cases c <;> norm_num [halfSign,direction]

theorem character_quarter (c : Part) :
    Character c (planeFrame 0 1 (π/2)) (-1) := by
  refine ⟨⟨Equiv.swap 0 1,![true,false,true],?_,?_⟩,by norm_num⟩
  · intro a x
    rw [plane_mulVec]
    funext i
    fin_cases i <;> norm_num [plane,axis,Pi.single_apply,position,signedPermutation,
      direction,Equiv.swap_apply_def]
    ring
  intro X hX σ
  rw [neg_one_mul]
  cases c
  · exact hX.swap_diagonal σ _
  have hp (τ : SpinConfiguration 2) :
      X τ = projectCoefficient .shear * Fixed.contraction (polarization .shear)
        (cubicAverage (polarization .shear) X τ) :=
    congrFun (hX.2.2.2.2.symm.trans (project_eq_cubicAverage .shear X)) τ
  rw [hp,hp σ]
  simp only [contraction_shear_polarization,cubicAverage_covariant _ X σ,
    Equiv.symm_swap,Equiv.swap_apply_left,Equiv.swap_apply_right]
  norm_num [direction]
  ring

theorem character_pairing (hν : IsFreeBoundaryState betaChi ν)
    {e : Equiv.Perm (Fin 3)} {s : Fin 3 → Bool}
    (hX : IsBoundedObservable X)
    (he : ∀ σ, X (σ ∘ signedPermutation e (direction ∘ s)) = k * X σ)
    (hk : k^2 = 1) (z : Spacing → Spacing) (a : Spacing) (l : Fin m → Fin 2)
    (x : Fin m → Site) :
    Gap.pairing ν X (spinWord z a l (signedPermutation e (direction ∘ s) ∘ x)) =
      k * Gap.pairing ν X (spinWord z a l x) := by
  have hi := integral_signedPermutation (Threshold.reflected hν).1.cubic e s
    (hX.mul (spinWord_bounded z a l x)).1
  simp only [he,mul_assoc,integral_const_mul] at hi
  rw [Gap.pairing,Gap.pairing,← hi,← mul_assoc,← sq,hk,one_mul]
  rfl

end Insertion.Radial.Mirror

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
