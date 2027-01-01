module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Motion.Probe
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Tactic.Positivity

/-! Uniform estimates for parameter derivatives on a compact
set. Restrict the total derivative to the slice through the
current parameter by an isometric inclusion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Gate

open Filter Set Metric
open QFTInfra.Foundation (Point)
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → Point 2 → ℝ}

theorem restrict (hf : ContDiff ℝ ∞ (Function.uncurry f)) (x : E) (n : ℕ)
    (v : Fin n → Point 2) :
    iteratedFDeriv ℝ n (f x) 0 v =
      iteratedFDeriv ℝ n (Function.uncurry f) (x,0) (fun i => (0,v i)) := by
  let L : Point 2 →L[ℝ] E × Point 2 := ContinuousLinearMap.inr ℝ E (Point 2)
  let g z := Function.uncurry f ((x,0) + z)
  have hg : ContDiff ℝ ∞ g := hf.comp (contDiff_const.add contDiff_id)
  have he : f x = g ∘ L := by
    funext y
    simp [g,L]
  rw [he,L.iteratedFDeriv_comp_right hg _ (by simp),map_zero]
  dsimp only [g]
  rw [iteratedFDeriv_comp_add_left,add_zero]
  rfl

def Control (n : ℕ) (f : E → Point 2 → ℝ) (R C : ℝ) : Prop :=
  ∀ x, ‖x‖ ≤ R → ∀ v : Fin n → Point 2, (∀ i, ‖v i‖ ≤ 1) →
    |iteratedFDeriv ℝ n (f x) 0 v| ≤ C ∧ ∀ y, ‖y‖ ≤ R →
      |iteratedFDeriv ℝ n (f x) 0 v - iteratedFDeriv ℝ n (f y) 0 v| ≤ C * dist x y

variable [ProperSpace E]

theorem control (hf : ContDiff ℝ ∞ (Function.uncurry f)) {R : ℝ}
    (hR : 0 ≤ R) (n : ℕ) : ∃ C ≥ (1:ℝ), Control n f R C := by
  let K := closedBall (0:E × Point 2) R
  have hd : ContDiff ℝ 1 (iteratedFDeriv ℝ n (Function.uncurry f)) :=
    hf.iteratedFDeriv_right (by simp)
  obtain ⟨A,hA⟩ := hd.contDiffOn.exists_lipschitzOnWith one_ne_zero
    (convex_closedBall _ _) (show IsCompact K from isCompact_closedBall ..)
  obtain ⟨B,hB⟩ := (isCompact_closedBall (0:E × Point 2) R).exists_bound_of_continuousOn
    hd.continuous.continuousOn
  have hx {x : E} (h : ‖x‖ ≤ R) : (x,(0:Point 2)) ∈ K := by
    simpa only [K,mem_closedBall,dist_zero_right,Prod.norm_def,norm_zero,max_le_iff] using And.intro h hR
  refine ⟨max 1 (max B (A:ℝ)),le_max_left ..,?_⟩
  intro x he v hv
  let w (i) : E × Point 2 := (0,v i)
  have hw (D : (E × Point 2) [×n]→L[ℝ] ℝ) : |D w| ≤ ‖D‖ := by
    rw [← Real.norm_eq_abs]
    refine (D.le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg _) ?_)
    exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => by
      unfold w; rw [Prod.norm_def,norm_zero]; exact max_le zero_le_one (hv i)
  rw [restrict hf]
  refine ⟨(hw _).trans ((hB _ (hx he)).trans
    ((le_max_left ..).trans (le_max_right ..))),fun y hy => ?_⟩
  have hh := hA.dist_le_mul _ (hx he) _ (hx hy)
  rw [Prod.dist_eq,dist_self,max_eq_left dist_nonneg,dist_eq_norm] at hh
  rw [restrict hf,← sub_apply]
  exact (hw _).trans (hh.trans (mul_le_mul_of_nonneg_right
    ((le_max_right ..).trans (le_max_right ..)) dist_nonneg))

theorem uniform (hf : ContDiff ℝ ∞ (Function.uncurry f)) {R : ℝ}
    (hR : 0 ≤ R) (N : ℕ) : ∃ C ≥ (1:ℝ), ∀ n ≤ N, Control n f R C := by
  choose C hC hc using control hf hR
  obtain ⟨B,hB⟩ := ((finite_Iic N).image C).bddAbove
  have he (i) (hi : i ≤ N) : C i ≤ B := hB (mem_image_of_mem _ hi)
  refine ⟨B,(hC 0).trans (he _ (Nat.zero_le N)),?_⟩
  intro n hn x hx v hv
  obtain ⟨hb,hh⟩ := hc n x hx v hv
  exact ⟨hb.trans (he _ hn),fun y hy => (hh y hy).trans
    (mul_le_mul_of_nonneg_right (he _ hn) dist_nonneg)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Gate
end
