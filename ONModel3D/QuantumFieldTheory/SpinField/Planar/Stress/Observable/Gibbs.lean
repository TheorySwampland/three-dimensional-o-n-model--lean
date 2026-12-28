module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Update
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Rotation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Center
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Calibration.Linear
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Axis

/-!
# The Gibbs identity for the signed tensor coefficient

For every fixed finite update, all signed permutations of the two antipodal
test spins are eventually outside the updated sites. The ordinary DLR equation
then preserves the projected measurement at each such radius. Its ratio limit
gives the tensor identity with the same calibration.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed

open Critical Critical.Interaction NonGaussian StatisticalMechanics Filter MeasureTheory
open QFTInfra.Lattice.MaximalCorrelation (signedPermutation)

variable {X Y : Observable} {ν : ProbabilityMeasure (SpinConfiguration 2)}
  {Λ : Finset Site}

theorem integral_projectAlong_mul (ν : ProbabilityMeasure (SpinConfiguration 2))
    (c : Part) (A : Tensor) (hX : IsBoundedObservable X) (hY : IsBoundedObservable Y) :
    (∫ σ, projectAlong c A X σ * Y σ ∂ν.toMeasure) =
      projectCoefficient c * ∑ π : Equiv.Perm (Fin 3), ∑ s : Fin 3 → Bool,
        contraction (polarization c) (cubeMatrix π s * A * (cubeMatrix π s).transpose) *
          ∫ σ, X (σ ∘ signedPermutation π (direction ∘ s)) * Y σ ∂ν.toMeasure := by
  have hi (π : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool) :=
    ((hX.reindex (signedPermutation π (direction ∘ s))).mul hY).integrable ν
  simp only [projectAlong_apply, mul_assoc, Finset.sum_mul]
  rw [integral_const_mul, integral_finsetSum]
  · congr 1
    refine Finset.sum_congr rfl fun π _ => ?_
    rw [integral_finsetSum]
    · simp only [integral_const_mul]
    · exact fun s _ => (hi π s).const_mul _
  · exact fun π _ => integrable_finsetSum _ fun s _ => (hi π s).const_mul _

private theorem signed_inverse (π : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool) :
    signedPermutation π (direction ∘ s) ∘
      signedPermutation π.symm (direction ∘ (s ∘ π.symm)) = id := by
  funext x i
  cases h : s i <;> simp [signedPermutation, h, direction]

theorem integral_signedPermutation_mul (hc : HasCubicSymmetry ν) (hX : IsBoundedObservable X)
    (hY : IsBoundedObservable Y) (π : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool) :
    (∫ σ, X (σ ∘ signedPermutation π (direction ∘ s)) * Y σ ∂ν.toMeasure) =
      ∫ σ, X σ * Y (σ ∘ signedPermutation π.symm (direction ∘ (s ∘ π.symm))) ∂ν.toMeasure := by
  have hi := integral_signedPermutation hc π s
    (hX.mul (hY.reindex (signedPermutation π.symm (direction ∘ (s ∘ π.symm))))).1
  simpa only [Function.comp_assoc, signed_inverse, Function.comp_id] using hi

theorem integral_projectAlong_gibbsAverage (hc : HasCubicSymmetry ν)
    (hg : IsGibbsState betaChi ν) (c : Part) (A : Tensor)
    (hX : IsBoundedObservable X) (hY : IsBoundedObservable Y)
    (he : ∀ π s σ η, Y (fillRegion Λ σ η ∘ signedPermutation π (direction ∘ s)) =
      Y (σ ∘ signedPermutation π (direction ∘ s))) :
    (∫ σ, projectAlong c A (gibbsAverage Λ X) σ * Y σ ∂ν.toMeasure) =
      ∫ σ, projectAlong c A X σ * Y σ ∂ν.toMeasure := by
  rw [integral_projectAlong_mul ν c A (hX.gibbsAverage Λ) hY,
    integral_projectAlong_mul ν c A hX hY]
  congr 1
  refine Finset.sum_congr rfl fun π _ => Finset.sum_congr rfl fun s _ => ?_
  rw [integral_signedPermutation_mul hc (hX.gibbsAverage Λ) hY, integral_signedPermutation_mul hc hX hY,
    integral_gibbsAverage_mul hg hX (hY.reindex _) (he _ _)]

private theorem outside_cube_image {r : ℕ} {x : Site} (hx : x ∉ box r)
    (π : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool) :
    signedPermutation π (direction ∘ s) x ∉ box r := by
  intro hm
  have hi := signedPermutation_mem_box π.symm (s ∘ π.symm) hm
  have he := congrFun (signed_inverse π.symm (s ∘ π.symm)) x
  simp only [Equiv.symm_symm, Function.comp_assoc, Equiv.symm_comp_self,
    Function.comp_id, Function.comp_apply, id_eq] at he
  exact hx (he ▸ hi)

private theorem outside_ray {r n : ℕ} (h : r < n) (c : Part) :
    n • ray c ∉ box r ∧ -(n • ray c) ∉ box r := by
  have h0 : (n • ray c) 0 = (n : ℤ) := by cases c <;> simp [ray]
  constructor
  · intro hx
    have hh := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hx 0)
    rw [h0] at hh
    omega
  · intro hx
    have hh := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hx 0)
    rw [Pi.neg_apply, h0] at hh
    omega

/-- Every radius larger than the update cube gives the original measurement. -/
theorem antipodal_projectAlong_gibbsAverage (hν : IsFreeBoundaryState betaChi ν)
    (Δ : ℝ) (c : Part) (A : Tensor) (hX : IsBoundedObservable X)
    {r n : ℕ} (hr : Λ ⊆ box r) (hn : r < n) :
    antipodal ν Δ c (projectAlong c A (gibbsAverage Λ X)) n =
      antipodal ν Δ c (projectAlong c A X) n := by
  have hc : HasCubicSymmetry ν := (Threshold.reflected hν).1.cubic
  have h := outside_ray hn c
  have hi := integral_projectAlong_gibbsAverage (Λ := Λ) hc (free_isGibbs hν) c A hX
    (pair_bounded (n • ray c))
  unfold antipodal
  dsimp only
  rw [hi]
  intro π s σ η
  have hul := mt (@hr _) (outside_cube_image h.1 π s)
  have hur := mt (@hr _) (outside_cube_image h.2 π s)
  simp only [Function.comp_apply, fillRegion, dite_eq_right hul, dite_eq_right hur]

/-- A finite DLR update acts as the identity on the tensor coefficient. -/
theorem Calibrated.dualTensor_gibbsAverage {Δ B : ℝ} {z : Spacing → Spacing} {D : Calibration}
    (h : Calibrated ν Δ B z D) (hν : IsFreeBoundaryState betaChi ν)
    (c : Part) (hX : IsScalarProbe X) (Λ : Finset Site) :
    dualTensor D c (gibbsAverage Λ X) = dualTensor D c X := by
  obtain ⟨r, hr⟩ := (eventually_subset_box Λ).exists
  apply contraction_ext
  intro A
  apply tendsto_nhds_unique_of_eventuallyEq (h.tendsto_dualTensor c (hX.gibbsAverage Λ) A)
    (h.tendsto_dualTensor c hX A)
  filter_upwards [eventually_gt_atTop r] with n hn
  rw [antipodal_projectAlong_gibbsAverage hν Δ c A hX.bounded hr hn]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed
end
