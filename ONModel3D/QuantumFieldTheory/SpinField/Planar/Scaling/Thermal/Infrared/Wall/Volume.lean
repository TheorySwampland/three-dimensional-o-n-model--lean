module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Wall.Estimate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Endpoint.Volume

/-! Pass the wall determinant estimate to each heated free state before
letting the mesh vary. Only the endpoint representatives must be continuous. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Wall

open Critical NonGaussian Filter MeasureTheory StatisticalMechanics
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Visible
open Stress.Fixed.Construction.Visible.Endpoint (Represents outerWidth)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {β C : ℝ} {k : ℕ}

theorem determinant (hν : IsFreeBoundaryState β ν)
    (hc : 0 < C) (he : Bound β C) (p : ℕ+) (n : ℕ)
    {X Y : Fin k → Observable} {A B : Fin k → ℝ}
    (hf : ∀ i, ∃ F, Represents ν (box (2*p.val) : Set Site) F (X i) (A i))
    (hg : ∀ j, ∃ G, Represents ν (box (96*(outerWidth p n).val) : Set Site)ᶜ G (Y j) (B j)) :
    |(Matrix.of fun i j => ∫ σ, X i σ * Y j σ ∂ν.toMeasure).det| ≤
      C^k * (∏ i, A i) * (∏ j, B j) * (C^k / Real.sqrt k.factorial)^n := by
  choose F hF using hf
  choose G hG using hg
  have hlim := (isFreeBoundaryState_iff_tendsto _ _ (fun _ => exterior 0)).mp hν
  let μ (m : ℕ) : ProbabilityMeasure (SpinConfiguration 2) := volumeLaw β (box m) 0 (exterior 0)
  have ht (i j : Fin k) :
      Tendsto (fun m => ∫ σ, F i σ * G j σ ∂(μ m).toMeasure) atTop
        (𝓝 (∫ σ, X i σ * Y j σ ∂ν.toMeasure)) := by
    rw [← (hF i).pair (hG j) (Visible.Endpoint.disjoint p n)]
    let R : C(SpinConfiguration 2, ℝ) := ⟨_, (hF i).continuous.fun_mul (hG j).continuous⟩
    exact ((ProbabilityMeasure.continuous_integral_continuousMap R).tendsto _).comp hlim
  have hdet := Visible.Wall.Approximation.tendsto_det
    (A := fun m => Matrix.of fun i j => ∫ σ, F i σ * G j σ ∂(μ m).toMeasure)
    (B := Matrix.of fun i j => ∫ σ, X i σ * Y j σ ∂ν.toMeasure) ht
  refine le_of_tendsto hdet.abs ?_
  filter_upwards [eventually_subset_box (box (96*Visible.Wall.s p.val n))] with m hm
  have h₁ (i) : 0 ≤ A i := (abs_nonneg _).trans ((hF i).bound (exterior 0))
  unfold Bound moment at he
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

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Wall
end
