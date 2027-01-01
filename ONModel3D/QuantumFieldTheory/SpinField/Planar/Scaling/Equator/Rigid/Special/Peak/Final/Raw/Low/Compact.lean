module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Raw.Germ
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Tactic.Positivity

/-! Common derivative and parameter variation bounds for functions
on a finite-dimensional parameter domain. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw.Low

open Filter MeasureTheory Real Set Metric
open QFTInfra.Foundation (Point)
open Source.Motion
open Source.Gate (width_pos)
open scoped Topology

variable {s t u h R q r L ℓ C K ε a : ℝ} {x : Point 2} {m : ℕ}

open scoped ContDiff

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {N : ℕ}

def Budget (f : E → ℝ) (N : ℕ) (R C : ℝ) :=
  ∀ j ≤ N, ∀ x : E, ‖x‖ ≤ R → ∀ V : Fin j → E, (∀ i, ‖V i‖ ≤ 1) →
    |iteratedFDeriv ℝ j f x V| ≤ C ∧
    ∀ y : E, ‖y‖ ≤ R →
      |iteratedFDeriv ℝ j f x V-iteratedFDeriv ℝ j f y V| ≤ C*dist x y

theorem norm_at {j : ℕ} (V : Fin j → E) (hV : ∀ i, ‖V i‖ ≤ 1)
    (D : E [×j]→L[ℝ] ℝ) : |D V| ≤ ‖D‖ := by
  rw [← Real.norm_eq_abs]
  exact (D.le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg _)
    (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun i _ => hV i)))

theorem compact [ProperSpace E] (hf : ContDiff ℝ ∞ f) (N : ℕ) (R : ℝ) :
    ∃ C ≥ (1:ℝ), Budget f N R C := by
  let K := closedBall (0:E) R
  have hs : IsCompact K := isCompact_closedBall _ _
  have hh (j : ℕ) : ∃ A : ℝ, ∀ x ∈ K, ‖iteratedFDeriv ℝ j f x‖ ≤ A ∧
      ∀ y ∈ K, dist (iteratedFDeriv ℝ j f x) (iteratedFDeriv ℝ j f y) ≤ A*dist x y := by
    have h : ContDiff ℝ 1 (iteratedFDeriv ℝ j f) := hf.iteratedFDeriv_right (by simp)
    obtain ⟨L,hL⟩ := h.contDiffOn.exists_lipschitzOnWith one_ne_zero
      (convex_closedBall _ _) hs
    obtain ⟨A,hA⟩ := hs.exists_bound_of_continuousOn h.continuous.continuousOn
    exact ⟨max A L,fun x hx => ⟨(hA x hx).trans (le_max_left ..),fun y hy =>
      (hL.dist_le_mul x hx y hy).trans (mul_le_mul_of_nonneg_right
        (le_max_right ..) dist_nonneg)⟩⟩
  choose A hA using hh
  obtain ⟨B,hB⟩ := ((finite_Iic N).image A).bddAbove
  refine ⟨max 1 B,le_max_left ..,?_⟩
  intro j hj x hx V hV
  have h : A j ≤ max 1 B := (hB (mem_image_of_mem _ hj)).trans (le_max_right ..)
  obtain ⟨h₁,h₂⟩ := hA j x (mem_closedBall_zero_iff.mpr hx)
  refine ⟨(norm_at V hV _).trans (h₁.trans h),fun y hy => ?_⟩
  have he := h₂ y (mem_closedBall_zero_iff.mpr hy)
  rw [dist_eq_norm] at he
  rw [← _root_.sub_apply]
  exact (norm_at V hV _).trans (he.trans (mul_le_mul_of_nonneg_right h dist_nonneg))

theorem affine {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] (hf : ContDiff ℝ ∞ f)
    (L : Y →L[ℝ] E) (p : E) (x : Y) {j : ℕ} (V : Fin j → Y) :
    iteratedFDeriv ℝ j (fun y => f (p+L y)) x V =
      iteratedFDeriv ℝ j f (p+L x) (fun i => L (V i)) := by
  let g (z : E) := f (p+z)
  have hg : ContDiff ℝ ∞ g := hf.comp (contDiff_const.add contDiff_id)
  change iteratedFDeriv ℝ j (g ∘ L) x V = _
  rw [L.iteratedFDeriv_comp_right hg _ (by simp)]
  change iteratedFDeriv ℝ j g (L x) (fun i => L (V i)) = _
  unfold g
  rw [iteratedFDeriv_comp_add_left]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw.Low
end
