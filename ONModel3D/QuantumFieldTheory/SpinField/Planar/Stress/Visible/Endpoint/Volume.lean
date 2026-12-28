module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Endpoint.Radial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Approximation.Limit

/-!
# The thermodynamic limit of the determinant estimate

The endpoint bounds are pointwise on the resampled words. Pass to
the free state for those continuous representatives and then restore
the original endpoint measurements, entry by entry.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Visible.Endpoint

open Critical Scaling NonGaussian Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open scoped Topology

open StatisticalMechanics

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {C : ℝ} {k : ℕ}

theorem Represents.moment {P : Set Site} {F X : Observable} {A : ℝ}
    (h : Represents ν P F X A) (μ : ProbabilityMeasure (SpinConfiguration 2)) :
    (∫ σ, |F σ| ∂μ.toMeasure) ≤ A := by
  have hi := (IsBoundedObservable.of_continuous h.continuous).integrable μ
  simpa only [integral_const, probReal_univ, one_smul] using
    integral_mono hi.abs (integrable_const A) h.bound

theorem determinant_bound (hν : IsFreeBoundaryState betaChi ν)
    (hc : 0 < C) (he : Wall.ContinuousEstimate C) (p : ℕ+) (n : ℕ)
    {X Y : Fin k → Observable} {A B : Fin k → ℝ}
    (hf : ∀ i, ∃ F, Represents ν (box (2*p.val) : Set Site) F (X i) (A i))
    (hg : ∀ j, ∃ G, Represents ν (box (96*(outerWidth p n).val) : Set Site)ᶜ G (Y j) (B j)) :
    |(Matrix.of fun i j => ∫ σ, X i σ * Y j σ ∂ν.toMeasure).det| ≤
      C^k * (∏ i, A i) * (∏ j, B j) * (C^k / Real.sqrt k.factorial)^n := by
  choose F hF using hf
  choose G hG using hg
  have hlim := (isFreeBoundaryState_iff_tendsto _ _ (fun _ => exterior 0)).mp hν
  let μ (m : ℕ) : ProbabilityMeasure (SpinConfiguration 2) := volumeLaw betaChi (box m) 0 (exterior 0)
  have ht (i j : Fin k) :
      Tendsto (fun m => ∫ σ, F i σ * G j σ ∂(μ m).toMeasure) atTop
        (𝓝 (∫ σ, X i σ * Y j σ ∂ν.toMeasure)) := by
    rw [← (hF i).pair (hG j) (disjoint p n)]
    let R : C(SpinConfiguration 2, ℝ) := ⟨_, (hF i).continuous.fun_mul (hG j).continuous⟩
    exact ((ProbabilityMeasure.continuous_integral_continuousMap R).tendsto _).comp hlim
  have hdet := Wall.Approximation.tendsto_det
    (A := fun m => Matrix.of fun i j => ∫ σ, F i σ * G j σ ∂(μ m).toMeasure)
    (B := Matrix.of fun i j => ∫ σ, X i σ * Y j σ ∂ν.toMeasure) ht
  refine le_of_tendsto hdet.abs ?_
  filter_upwards [eventually_subset_box (box (96*Wall.s p.val n))] with m hm
  have h₁ (i) : 0 ≤ A i := (abs_nonneg _).trans ((hF i).bound (exterior 0))
  refine (he p.val n k p.pos (box m) hm F G (fun i => (hF i).continuous)
    (fun j => (hG j).continuous) (fun i => (hF i).support) (fun j => (hG j).support)).trans ?_
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  refine mul_le_mul (mul_le_mul_of_nonneg_left ?_ (pow_nonneg hc.le _)) ?_ ?_
    (mul_nonneg (pow_nonneg hc.le _) (Finset.prod_nonneg fun i _ => h₁ i))
  · exact Finset.prod_le_prod₀ (fun _ _ => integral_nonneg fun _ => abs_nonneg _)
      (fun i _ => (hF i).moment _)
  · exact Finset.prod_le_prod₀ (fun _ _ => integral_nonneg fun _ => abs_nonneg _)
      (fun j _ => (hG j).moment _)
  · exact Finset.prod_nonneg fun _ _ => integral_nonneg fun _ => abs_nonneg _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Visible.Endpoint
end
