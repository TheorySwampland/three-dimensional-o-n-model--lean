module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Ward.Profile
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Contact.Variation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Overlap.Vanish
public import ONModel3D.StatisticalMechanics.GibbsLimit

/-!
# Rotating one of two spins against the far source

The angle is one at the first spin and zero at the second spin and on the
source. The derivative of the word is the word with the other component at
the first spin, and the flux of the angle is a sum over the six faces.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Ward

open Critical NonGaussian MeasureTheory Filter
open StatisticalMechanics StatisticalMechanics.PhaseDiagram.Infrared
open Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.Displacement
open Stress.Fixed.Construction.Displacement.Fold (leg continuous_leg)
open Finset (Icc)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {L l : ℕ} {x x' : Site} {H : Observable}

theorem generator_zero (v : SpinSpace 2) : (Current.generator v) (0 : Fin 2) = -v (1 : Fin 2) := by
  change v.ofLp 0 * (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)).ofLp 0 -
    v.ofLp 1 * (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)).ofLp 0 = -v.ofLp 1
  simp

/-- The derivative of the word under the rotation of the box. -/
theorem word_deriv (hx : angle L l x = 1) (hx' : angle L l x' = 0)
    (hd : DependsOn H {u | angle L l u = 0}) (t : ℝ) (σ : SpinConfiguration 2) :
    HasDerivAt (fun r => (leg 0 x * leg 0 x' * H) (flow Contact.rotation (angle L l) r σ))
      (-(leg 1 x * leg 0 x' * H) (flow Contact.rotation (angle L l) t σ)) t := by
  have hf (r : ℝ) (u : Site) (hu : angle L l u = 0) :
      flow Contact.rotation (angle L l) r σ u = σ u := by
    apply Subtype.ext
    rw [flow_apply, hu, mul_zero, Generator.rotation_zero_apply]
  have hH (r : ℝ) : H (flow Contact.rotation (angle L l) r σ) = H σ := hd fun u hu => hf r u hu
  have hs (r : ℝ) : leg 0 x' (flow Contact.rotation (angle L l) r σ) = leg 0 x' σ :=
    congrArg (fun s : Spin 2 => s.val 0) (hf r x' hx')
  have h₁ := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_flow Contact.rotation (angle L l) t σ x)
  have h₂ : HasDerivAt (fun r => leg 0 x (flow Contact.rotation (angle L l) r σ))
      (-leg 1 x (flow Contact.rotation (angle L l) t σ)) t := by
    refine h₁.congr_deriv ?_
    rw [hx, one_smul]
    exact generator_zero _
  have h₃ := (h₂.mul_const (leg 0 x' σ)).mul_const (H σ)
  have hl : (fun r => (leg 0 x * leg 0 x' * H) (flow Contact.rotation (angle L l) r σ)) =
      fun r => leg 0 x (flow Contact.rotation (angle L l) r σ) * leg 0 x' σ * H σ := by
    funext r
    rw [Pi.mul_apply, Pi.mul_apply, hs, hH]
  rw [hl]
  refine h₃.congr_deriv ?_
  rw [Pi.mul_apply, Pi.mul_apply, hs, hH]
  ring

/-- One bond, the two spins and the source. -/
def bondWord (ν : ProbabilityMeasure (SpinConfiguration 2)) (x x' : Site) (H : Observable)
    (i : Fin 3) (s t u : ℤ) : ℝ :=
  ∫ σ, Current.bond betaChi i (site (s, t, u)) σ * (leg 0 x * leg 0 x' * H) σ ∂ν.toMeasure

theorem bond_continuous (i : Fin 3) (y : Site) : Continuous (Current.bond betaChi i y) :=
  Stiffness.Ward.continuous_current i y

/-- The exact identity on the lattice. -/
theorem box_ward (hν : IsFreeBoundaryState betaChi ν) (hL : 2 ≤ L) (hH : Continuous H)
    (hx : angle L l x = 1) (hx' : angle L l x' = 0)
    (hd : DependsOn H {u | angle L l u = 0}) :
    let J := bondWord ν x x' H
    (∫ σ, (leg 1 x * leg 0 x' * H) σ ∂ν.toMeasure) =
      ∑ t ∈ Icc (-(l : ℤ)) l, ∑ u ∈ Icc (-(l : ℤ)) l,
        (1 / 2 * (J 0 L t u + J 0 (L - 1) t u) - 1 / 2 * (J 0 0 t u + J 0 (-1) t u)) +
      ∑ s ∈ Icc (0 : ℤ) L, ramp L s * (∑ u ∈ Icc (-(l : ℤ)) l,
        (J 1 s l u - J 1 s (-(l : ℤ) - 1) u)) +
      ∑ s ∈ Icc (0 : ℤ) L, ramp L s * (∑ t ∈ Icc (-(l : ℤ)) l,
        (J 2 s t l - J 2 s t (-(l : ℤ) - 1))) := by
  intro J
  let P : Observable := leg 0 x * leg 0 x' * H
  have hP : Continuous P := ((continuous_leg 0 x).mul (continuous_leg 0 x')).mul hH
  have hG : Continuous fun σ => -(leg 1 x * leg 0 x' * H) σ :=
    (((continuous_leg 1 x).mul (continuous_leg 0 x')).mul hH).neg
  have hw := Stiffness.Ward.flux_identity (free_isGibbs hν) Contact.generator_skew (angle L l)
    hP hG fun t σ => word_deriv hx hx' hd t σ
  rw [integral_neg, neg_neg] at hw
  rw [← hw]
  let I : C(SpinConfiguration 2, ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun f => ∫ σ, f σ * P σ ∂ν.toMeasure
      map_add' := fun f g => by
        simp only [ContinuousMap.add_apply, add_mul]
        exact integral_add (Stiffness.Ward.integrable_product f.continuous hP)
          (Stiffness.Ward.integrable_product g.continuous hP)
      map_smul' := fun c f => by
        simp only [ContinuousMap.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul,
          RingHom.id_apply] }
  let B (i : Fin 3) (s t u : ℤ) : C(SpinConfiguration 2, ℝ) :=
    ⟨Current.bond betaChi i (site (s, t, u)), bond_continuous i _⟩
  let F : C(SpinConfiguration 2, ℝ) :=
    ∑ t ∈ Icc (-(l : ℤ)) l, ∑ u ∈ Icc (-(l : ℤ)) l,
        ((1 / 2 : ℝ) • (B 0 L t u + B 0 (L - 1) t u) -
          (1 / 2 : ℝ) • (B 0 0 t u + B 0 (-1) t u)) +
      ∑ s ∈ Icc (0 : ℤ) L, ramp L s • (∑ u ∈ Icc (-(l : ℤ)) l,
        (B 1 s l u - B 1 s (-(l : ℤ) - 1) u)) +
      ∑ s ∈ Icc (0 : ℤ) L, ramp L s • (∑ t ∈ Icc (-(l : ℤ)) l,
        (B 2 s t l - B 2 s t (-(l : ℤ) - 1)))
  have hF (σ : SpinConfiguration 2) :
      Stiffness.Ward.flux betaChi Current.generator (angle L l) σ = F σ := by
    rw [flux_faces hL]
    simp only [F, ContinuousMap.add_apply, ContinuousMap.sum_apply, ContinuousMap.sub_apply,
      ContinuousMap.smul_apply, smul_eq_mul]
    rfl
  have hI : (∫ σ, Stiffness.Ward.flux betaChi Current.generator (angle L l) σ * P σ
      ∂ν.toMeasure) = I F := integral_congr_ae (.of_forall fun σ => congrArg (· * P σ) (hF σ))
  rw [hI]
  simp only [F, map_add, map_sum, map_sub, map_smul, smul_eq_mul]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Ward
end
