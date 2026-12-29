module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint.Covariant.Step

/-!
# Primary covariance of the joint kernel

The stress kernel is covariant, and every current splits into two spins
in the presence of all other insertions. The joint kernel is therefore
covariant under similarities and under the inversion.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint

open Critical.Interaction hiding radius
open Critical QFTInfra.CFT QFTInfra.Foundation QFTInfra.Field.CorrelationFunction
open Function Filter
open scoped Topology


variable {μ : FieldLaw 2} {K : Kernel 2} {Δ Bj Bt : ℝ} {P : Current.Mixed}
    {Q : ScalarStressKernel 2 (Fin 2)} {G : Mixed} {T : Stress.Insertion}

/-- Covariance of the stress kernel passes to all mixed words. -/
theorem primary_covariance (hs : IsSplit Δ Bj Bt P Q G) (hQ : Q.IsPrimary fun _ => Δ) :
    PrimaryCovariance G (CurrentStressKernel.dimension fun _ => Δ)
      CurrentStressKernel.transform where
  similarity n l x hx A b s hA hs' := by
    have hp {k : ℕ} (f : Fin k → ℝ) : ∏ i, s ^ (-f i) = s ^ (-(∑ i, f i)) := by
      rw [← Finset.sum_neg_distrib, Real.rpow_sum_of_pos hs']
    have h := Covariant.holds (Covariant.similarity hA hs' b) hs
      (fun n l x hx _ => ((hQ n l x hx).1 A b s hA hs').trans (by rw [hp])) l hx
      fun _ => Set.mem_univ _
    rw [Covariant.Holds, hp] at h
    exact h
  inversion n l x hx h₀ := by
    have hp {k : ℕ} (x : Config 2 k) (f : Fin k → ℝ) :
        ∏ i, ((radius (x i) ^ 2)⁻¹) ^ (-f i) = ∏ i, radius (x i) ^ (2 * f i) := by
      refine Finset.prod_congr rfl fun i _ => ?_
      have hr : 0 ≤ radius (x i) := Real.sqrt_nonneg _
      rw [Real.inv_rpow (sq_nonneg _), Real.rpow_neg (sq_nonneg _), inv_inv,
        ← Real.rpow_natCast, ← Real.rpow_mul hr]
      norm_num
    have h := Covariant.holds Covariant.inversion hs
      (fun n l x hx hD => ((hQ n l x hx).2 hD).trans (by rw [hp])) l hx h₀
    rw [Covariant.Holds, hp] at h
    exact h

/-- Primary covariance from the fixed stress tensor. -/
theorem covariance_of_stress (hs : IsSplit Δ Bj Bt P Q G)
    (hT : Stress.IsConformalStressTensor μ K Δ Bt Q T) :
    PrimaryCovariance G (CurrentStressKernel.dimension fun _ => Δ)
      CurrentStressKernel.transform :=
  primary_covariance hs hT.conformal.primary

/-- All common conditions for primaries, given reflection positivity. -/
theorem primary_correlation (hs : IsSplit Δ Bj Bt P Q G)
    (hT : Stress.IsConformalStressTensor μ K Δ Bt Q T)
    (hp : SeparatedKernel.IsReflectionPositive G (reflection (axis (0 : Axis 2))).mulVec
      (CurrentStressKernel.transform (reflection (axis (0 : Axis 2))))) :
    IsPrimaryCorrelation G (CurrentStressKernel.dimension fun _ => Δ)
      CurrentStressKernel.transform where
  smooth := hs.smooth
  permutation := hs.permutation
  positive := hp
  primary := covariance_of_stress hs hT

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint
end
