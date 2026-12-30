module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Round.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Radial
public import UniqueCFT.Geometry.Wedge.Conjugate

/-! The physical space with its disks, its dilation, its heat, its cone and the two
conjugations. The only facts about multipliers that are not consequences of the
local structure are their covariance under the dilation and the inversion. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical

open UniqueCFT.Geometry.Wedge (Flow Motion conjugate mem_conjugate conjugate_commutant)
open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Disks, cone, dilation and heat on one space. J is the conjugation of the unit disk and
C the time reversal. -/
structure Stage (M : Set ℂ → VonNeumannAlgebra H) (D : VonNeumannAlgebra H) (P : Set H) (Ω : H)
    (J C : Conjugation H) (l : Flow (Motion H)) (p : ℝ → H →L[ℂ] H) : Prop where
  round : Round M D P
  heats : Heats J l p
  vacuum : Ω ∈ P
  fixed : ∀ t, l t Ω = Ω
  fixed_flip : J.act Ω = Ω
  dilate : ∀ t ρ, 0 < ρ → conjugate (l t) (M (disc ρ)) = M (disc (Real.exp t * ρ))
  inside : J.image (M (disc 1)) = (M (disc 1)).commutant
  past : ∀ ρ, 0 < ρ → C.image (M (disc ρ)) = M (disc ρ)
  commute_flip : ∀ x, C.act (J.act x) = J.act (C.act x)
  commute_scale : ∀ t x, C.act (l t x) = l t (C.act x)
  real : ∀ x ∈ P, C.act x = x
  heat : ∀ a, 0 ≤ a → ∀ x ∈ P, p a x ∈ P
  rigid : ∀ w : Motion H, w Ω = Ω → (∀ ρ, 0 < ρ → conjugate w (M (disc ρ)) = M (disc ρ)) →
    (∀ t x, w (l t x) = l t (w x)) ∧ ∀ a, 0 ≤ a → ∀ x, w (p a x) = p a (w x)

/-- The multipliers are mapped to multipliers by the inversion and by the dilation. -/
structure Geometric (D : VonNeumannAlgebra H) (J C : Conjugation H) (l : Flow (Motion H)) : Prop where
  flip : ∀ A ∈ D, J.push (C.push A) ∈ D
  scale : ∀ t, ∀ A ∈ D, (l t).conjStarAlgEquiv A ∈ D

variable {M : Set ℂ → VonNeumannAlgebra H} {D : VonNeumannAlgebra H} {P : Set H} {Ω : H}
    {J C : Conjugation H} {l : Flow (Motion H)} {p : ℝ → H →L[ℂ] H}

/-- The inversion in the circle of radius exp κ. -/
@[expose] def inverse (J C : Conjugation H) (l : Flow (Motion H)) (κ : ℝ) : Motion H :=
  (C.act.trans J.act).trans (l (2 * κ))

omit [CompleteSpace H] in
theorem inverse_apply (κ : ℝ) (x : H) : inverse J C l κ x = l (2 * κ) (J.act (C.act x)) := rfl

/-- The inversion as a bounded operator. -/
@[expose] def flipped (J C : Conjugation H) (l : Flow (Motion H)) (κ : ℝ) : H →L[ℂ] H :=
  (inverse J C l κ).toLinearIsometry.toContinuousLinearMap

omit [CompleteSpace H] in
theorem flipped_apply (κ : ℝ) (x : H) : flipped J C l κ x = l (2 * κ) (J.act (C.act x)) := rfl

omit [CompleteSpace H] in
theorem flow_symm (l : Flow (Motion H)) (t : ℝ) (x : H) : (l t).symm x = l (-t) x := by
  rw [LinearIsometryEquiv.symm_apply_eq, Heats.dilate_add, add_neg_cancel, l.zero]
  rfl

/-- Conjugation by the dilation with the opposite parameter. -/
theorem flow_back (l : Flow (Motion H)) (t : ℝ) (A : H →L[ℂ] H) :
    (l (-t)).conjStarAlgEquiv ((l t).conjStarAlgEquiv A) = A := by
  refine ContinuousLinearMap.ext fun x => ?_
  simp only [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, flow_symm, neg_neg, Heats.dilate_add]
  simp only [neg_add_cancel, l.zero]
  rfl

namespace Stage

variable (S : Stage M D P Ω J C l p)
include S

theorem flip_scale (t : ℝ) (x : H) : J.act (l t x) = l (-t) (J.act x) := by
  have h := S.heats.flip t (J.act x)
  rwa [J.twice] at h

theorem inverse_twice (κ : ℝ) (x : H) : inverse J C l κ (inverse J C l κ x) = x := by
  rw [inverse_apply, inverse_apply, S.commute_scale, S.flip_scale, S.commute_flip, J.twice, C.twice,
    Heats.dilate_add, add_neg_cancel, l.zero]
  rfl

theorem flipped_square (κ : ℝ) : flipped J C l κ * flipped J C l κ = 1 :=
  ContinuousLinearMap.ext (S.inverse_twice κ)

theorem flipped_adjoint (κ : ℝ) : (flipped J C l κ).adjoint = flipped J C l κ := by
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro x y
  have h := (inverse J C l κ).inner_map_map x (inverse J C l κ y)
  rw [S.inverse_twice] at h
  exact h

/-- Conjugation by the inversion. -/
theorem flipped_conjugate (κ : ℝ) (A : H →L[ℂ] H) :
    flipped J C l κ * A * flipped J C l κ = (l (2 * κ)).conjStarAlgEquiv (J.push (C.push A)) := by
  refine ContinuousLinearMap.ext fun x => ?_
  rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply]
  change l (2 * κ) (J.act (C.act (A (l (2 * κ) (J.act (C.act x)))))) =
    l (2 * κ) (J.act (C.act (A (C.act (J.act ((l (2 * κ)).symm x))))))
  rw [flow_symm, S.flip_scale, neg_neg, S.commute_scale, S.commute_flip]

end Stage

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical
end
