module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Common.Stokes.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Flux.Expansion
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-! Uniform estimates for the matrix divergence. Evaluation on a
coordinate axis has norm at most one. The six scalar entries in a
row and its transpose account for the constant in every order. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Common.Stokes

open Critical Stress QFTInfra.Foundation
open OrderedPhase.Wick (axisDerivative)
open Stress.Fixed.Construction.Response.Flux (field field_smooth hessian hessian_smooth Regular)
open scoped ContDiff

variable {n : ℕ} {K : ℝ}

theorem axis_bound (f : RealTest) (j : Fin 3) (n : ℕ) (p : Point 2) :
    ‖iteratedFDeriv ℝ n (axisDerivative j f) p‖ ≤ ‖iteratedFDeriv ℝ (n+1) f p‖ := by
  have h : ContDiff ℝ ∞ (fderiv ℝ f) := (f.smooth ⊤).fderiv_right (by simp)
  change ‖iteratedFDeriv ℝ n (fun x => fderiv ℝ f x (Pi.single j 1)) p‖ ≤ _
  refine (norm_iteratedFDeriv_clm_apply_const h.contDiffAt (by simp)).trans ?_
  rw [Pi.norm_single,norm_one,one_mul,norm_iteratedFDeriv_fderiv]

theorem entry_bound (A : Potential) (p : Point 2)
    (h : ∀ i j, ‖iteratedFDeriv ℝ (n+1) (A i j) p‖ ≤ K) (i : Fin 3) :
    ‖iteratedFDeriv ℝ n (velocity A i) p‖ ≤ 6 * K := by
  let f (j : Fin 3) : RealTest := axisDerivative j (A i j - A j i)
  have he : ⇑(velocity A i) = fun x => ∑ j, f j x := by
    funext x
    rw [velocity,Fin.sum_univ_three,Fin.sum_univ_three]
    rfl
  have hu (j : Fin 3) : ‖iteratedFDeriv ℝ n (f j) p‖ ≤ K + K := by
    refine (axis_bound (A i j - A j i) j n p).trans ?_
    change ‖iteratedFDeriv ℝ (n+1) (⇑(A i j) - ⇑(A j i)) p‖ ≤ _
    rw [iteratedFDeriv_sub_apply ((A i j).smooth _).contDiffAt ((A j i).smooth _).contDiffAt]
    exact (norm_sub_le ..).trans (add_le_add (h i j) (h j i))
  rw [he,iteratedFDeriv_fun_sum_apply (f := fun j => ⇑(f j))
    (fun j _ => ((f j).smooth _).contDiffAt)]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun j _ => hu j)).trans_eq ?_)
  rw [Fin.sum_univ_three]
  ring

theorem field_bound (A : Potential) (p : Point 2)
    (h : ∀ i j, ‖iteratedFDeriv ℝ (n+1) (A i j) p‖ ≤ K) :
    ‖iteratedFDeriv ℝ n (field (velocity A)) p‖ ≤ 6*K := by
  have hK := (norm_nonneg _).trans (h 0 0)
  apply ContinuousMultilinearMap.opNorm_le_bound (by positivity)
  intro v
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  let L : Point 2 →L[ℝ] ℝ := ContinuousLinearMap.proj i
  have ht : iteratedFDeriv ℝ n (field (velocity A)) p v i =
      iteratedFDeriv ℝ n (velocity A i) p v := by
    change _ = iteratedFDeriv ℝ n (L ∘ field (velocity A)) p v
    rw [L.iteratedFDeriv_comp_left (field_smooth _).contDiffAt (by simp)]
    rfl
  rw [ht]
  exact ((iteratedFDeriv ℝ n (velocity A i) p).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (entry_bound A p h i) (by positivity))

theorem regular (A : Potential) {K : ℝ} (hK : 0 < K)
    (h₃ : ∀ i j p, ‖iteratedFDeriv ℝ 3 (A i j) p‖ ≤ K)
    (h₄ : ∀ i j p, ‖iteratedFDeriv ℝ 4 (A i j) p‖ ≤ K) :
    Regular (field (velocity A)) (6 * K) := by
  have hs := field_smooth (velocity A)
  refine ⟨hs,by positivity,fun p => ?_,fun o y => ?_⟩
  · rw [hessian,← norm_iteratedFDeriv_one,norm_iteratedFDeriv_fderiv]
    exact field_bound A p (fun i j => h₃ i j p)
  refine (convex_univ (𝕜 := ℝ) (E := Point 2)).norm_image_sub_le_of_norm_fderiv_le
    (fun p _ => (hessian_smooth hs).differentiable (by simp) p) ?_
    (Set.mem_univ o) (Set.mem_univ y)
  intro p _
  rw [hessian,← norm_iteratedFDeriv_one,norm_iteratedFDeriv_fderiv,norm_iteratedFDeriv_fderiv]
  exact field_bound A p (fun i j => h₄ i j p)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Common.Stokes
