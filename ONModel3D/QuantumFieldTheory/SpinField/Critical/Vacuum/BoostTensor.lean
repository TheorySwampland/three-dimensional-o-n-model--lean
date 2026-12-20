module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Vacuum.TimeWard

/-! Modified from OSReconstruction, Chapter VI CoupledWard
(ModularPhysics contributors, Apache-2.0). The continuation is
specified by the Ward identity for one labelled stage. The term
with positive imaginary height remains in the tensor identity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Vacuum

open OSReconstruction OSReconstruction.OSIIChapterV OSReconstruction.OSIIChapterVI
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Reconstruction
open MeasureTheory Filter QFTInfra.Foundation QFTInfra.OsterwalderSchraderAxiom
open scoped Topology Distributions Matrix.Norms.Operator LineDeriv
open Set

variable {N : ℕ+} {k : ℕ} {M : MomentFamily N} {A : OSIITimeContinuationStage 2 k}

set_option maxHeartbeats 600000 in
theorem boost_tensor_compact
    (G : OSIIFullTimeStageVladimirovGrowthData A)
    (hw : TimeWard A)
    (a : Fin 2) (y : Fin k → ℝ) (hy : y ∈ osiiTimePositiveCone k)
    (phi : SchwartzMap (Fin k → ℝ) ℂ)
    (chi : SchwartzMap (Section43SpatialSpace 2 k) ℂ)
    (hphi : HasCompactSupport (phi : (Fin k → ℝ) → ℂ)) :
    osiiCoupledTimeSlice A y
        (osiiCoupledBoostDeriv 2 k a (section43TimeSpatialTensor 2 k phi chi)) =
      (-Complex.I) * osiiCoupledTimeSlice A y
        (osiiCoupledSpatialDeriv 2 k (osiiSpatialAxisCLM 2 k a y)
          (section43TimeSpatialTensor 2 k phi chi)) := by
  let J := G.coupledTimeSliceCLM y hy
  let z := fun x => osiiMinkowskiTimeApproach y x 1
  let P (j : Fin k) (x : Fin k → ℝ) :=
    timePairingPartial A (spatialCoordinateMultiplier j a chi) j (z x) * phi x
  let Q (j : Fin k) (x : Fin k → ℝ) :=
    A.distribution (z x) (∂_{EuclideanSpace.single (j, a) (1 : ℝ)} chi) * phi x
  let R (j : Fin k) (x : Fin k → ℝ) := (x j : ℂ) * Q j x
  have hsource : SCV.SupportsInOpen (phi : (Fin k → ℝ) → ℂ) Set.univ :=
    ⟨hphi, Set.subset_univ _⟩
  have hP (j : Fin k) : Integrable (P j) :=
    SCV.integrable_continuousOn_mul_schwartz_of_supportsInOpen isOpen_univ
      (continuous_wickRestriction G.fullCarrier
        (differentiableOn_timePairingPartial A _ j).continuousOn y hy).continuousOn hsource
  have hQ (j : Fin k) : Integrable (Q j) :=
    SCV.integrable_continuousOn_mul_schwartz_of_supportsInOpen isOpen_univ
      (continuous_wickRestriction G.fullCarrier (A.weaklyHolomorphic _).continuousOn
        y hy).continuousOn hsource
  have hR (j : Fin k) : Integrable (R j) := by
    have h := SCV.integrable_continuousOn_mul_schwartz_of_supportsInOpen isOpen_univ
      (((Complex.continuous_ofReal.comp (continuous_apply j)).mul
        (continuous_wickRestriction G.fullCarrier (A.weaklyHolomorphic
          (∂_{EuclideanSpace.single (j, a) (1 : ℝ)} chi)).continuousOn
            y hy)).continuousOn) hsource
    simpa only [R, Q, z, Function.comp_apply, Pi.mul_apply, mul_assoc] using h
  have hpoint (x : Fin k → ℝ) :
      (∑ j : Fin k, (Complex.I * P j x + R j x + Complex.I * (y j : ℂ) * Q j x)) = 0 := by
    have hz : z x ∈ A.carrier := by
      rw [G.fullCarrier]
      exact osiiMinkowskiTimeApproach_mem hy zero_lt_one
    have hward := hw a chi (z x) hz
    calc
      _ = ∑ j : Fin k, Complex.I * (P j x + ((y j : ℂ) - (x j : ℂ) * Complex.I) * Q j x) := by
        apply Finset.sum_congr rfl
        intro j _
        exact (OSIIFullTimeStageVladimirovGrowthData.wickWard_algebra (P j x) (Q j x) (x j) (y j)).symm
      _ = Complex.I * timeWardDefect A a chi (z x) * phi x := by
        rw [timeWardDefect, Finset.mul_sum, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro j _
        simp only [P, Q, z, osiiMinkowskiTimeApproach, Complex.ofReal_one, one_mul]
        ring
      _ = 0 := by rw [hward]; simp
  have hint : (∑ j : Fin k,
      (Complex.I * (∫ x, P j x) + (∫ x, R j x) + Complex.I * (y j : ℂ) * (∫ x, Q j x))) = 0 := by
    calc
      _ = ∑ j : Fin k, ∫ x, (Complex.I * P j x + R j x + Complex.I * (y j : ℂ) * Q j x) := by
        apply Finset.sum_congr rfl
        intro j _
        have hsum := integral_add (((hP j).const_mul Complex.I).add (hR j))
          ((hQ j).const_mul (Complex.I * (y j : ℂ)))
        have hfirst := integral_add ((hP j).const_mul Complex.I) (hR j)
        change (∫ x, Complex.I * P j x + R j x + Complex.I * (y j : ℂ) * Q j x) =
          (∫ x, Complex.I * P j x + R j x) + (∫ x, Complex.I * (y j : ℂ) * Q j x) at hsum
        change (∫ x, Complex.I * P j x + R j x) =
          (∫ x, Complex.I * P j x) + (∫ x, R j x) at hfirst
        rw [hfirst, integral_const_mul, integral_const_mul] at hsum
        exact hsum.symm
      _ = ∫ x, ∑ j : Fin k, (Complex.I * P j x + R j x + Complex.I * (y j : ℂ) * Q j x) :=
        (integral_finsetSum _ (fun j _ =>
          (((hP j).const_mul Complex.I).add (hR j)).add
            ((hQ j).const_mul (Complex.I * (y j : ℂ))))).symm
      _ = 0 := by simp only [hpoint, integral_zero]
  have hJ (psi : SchwartzMap (Fin k → ℝ) ℂ)
      (kappa : SchwartzMap (Section43SpatialSpace 2 k) ℂ) :
      J (section43TimeSpatialTensor 2 k psi kappa) =
        ∫ x, A.distribution (z x) kappa * psi x := by
    simpa only [J, z, one_smul, osiiFullTimeBoundaryPairing,
      OSIIFullTimeStageVladimirovGrowthData.coupledTimeSliceCLM_apply] using
      osiiCoupledTimeSlice_tensor A y 1 psi kappa
  have hJx (j : Fin k) :
      J (section43TimeSpatialTensor 2 k
        (∂_{(Pi.single j (1 : ℝ) : Fin k → ℝ)} phi)
        (spatialCoordinateMultiplier j a chi)) = Complex.I * (∫ x, P j x) := by
    rw [hJ]
    exact integral_wickTrace_mul_lineDeriv G.fullCarrier
      (spatialCoordinateMultiplier j a chi) y hy j phi hphi
  have hJt (j : Fin k) :
      J (section43TimeSpatialTensor 2 k (timeCoordinateMultiplier j phi)
        (∂_{EuclideanSpace.single (j, a) (1 : ℝ)} chi)) = ∫ x, R j x := by
    rw [hJ]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun x => by
      simp only [timeCoordinateMultiplier_apply, R, Q]
      ring
  have hJq (j : Fin k) :
      J (section43TimeSpatialTensor 2 k phi
        (∂_{EuclideanSpace.single (j, a) (1 : ℝ)} chi)) = ∫ x, Q j x := hJ _ _
  change J (osiiCoupledBoostDeriv 2 k a (section43TimeSpatialTensor 2 k phi chi)) =
    (-Complex.I) * J (osiiCoupledSpatialDeriv 2 k (osiiSpatialAxisCLM 2 k a y)
      (section43TimeSpatialTensor 2 k phi chi))
  rw [osiiCoupledBoostDeriv_tensor, osiiCoupledSpatialDeriv_axis_tensor,
    map_sum, map_sum]
  simp only [map_add, map_smul, smul_eq_mul]
  simp_rw [hJx, hJt, hJq]
  rw [Finset.sum_add_distrib] at hint
  have hlast : (∑ j : Fin k, Complex.I * (y j : ℂ) * (∫ x, Q j x)) =
      Complex.I * ∑ j : Fin k, (y j : ℂ) * (∫ x, Q j x) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hlast] at hint
  linear_combination hint

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Vacuum
end
