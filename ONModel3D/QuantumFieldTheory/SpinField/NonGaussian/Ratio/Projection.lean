module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Mixed
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-! Simultaneously rotate all scalar probes into one coordinate and remove
the spatial cutoff there. Equal or overlapping probes are allowed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Ratio

open Critical Filter MeasureTheory StatisticalMechanics.PhaseDiagram
open scoped InnerProductSpace Topology

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {F : Spacing → SpinConfiguration N → Field N} {z : Spacing → Spacing}
  {hg : ∀ x, 0 ≤ spinTwoPoint ν x} {n : ℕ} {e : SpinSpace N}
  {f : Fin n → RealTest} {g : Fin n → SpinTest N}

/-- An orthogonal change of internal coordinates acts simultaneously on
all vector tests. This uses the exact lattice sum for each configuration. -/
theorem mixedMoment_rotate (hs : IsSpinSymmetric ν) (hF : IsLatticeField z F)
    (a : Spacing) (U : SpinSpace N ≃ₗᵢ[ℝ] SpinSpace N) {p : Fin n → SpinTest N}
    (h : ∀ j x, g j x = U (p j x)) :
    mixedMoment (ν.map (F a)) g = mixedMoment (ν.map (F a)) p := by
  have he (σ : SpinConfiguration N) (j : Fin n) :
      F a (rotate U σ) (g j) = F a σ (p j) := by
    apply (((hF a).2 (rotate U σ) (g j)).congr_fun _).unique ((hF a).2 σ (p j))
    intro x
    rw [h]
    unfold rotate
    rw [U.inner_map_map]
  have hc := (OrderedPhase.continuous_product g).comp (hF.continuous a)
  rw [hF.mixedMoment_map, hF.mixedMoment_map]
  simpa only [Function.comp_apply, he] using (hs.integral_rotate U hc).symm

/-- Any fixed unit projection has the same mixed moments as one coordinate.
The reflection depends on the direction alone, independently of the mesh. -/
theorem mixedMoment_eq_component (hs : IsSpinSymmetric ν) (hF : IsLatticeField z F)
    (a : Spacing) (i : Fin N) (he : ‖e‖ = 1) (h : ∀ j x, g j x = f j x • e) :
    mixedMoment (ν.map (F a)) g =
      mixedMoment (ν.map (F a)) (fun j => componentTest i (f j)) := by
  let v : SpinSpace N := EuclideanSpace.single i (1 : ℝ)
  have hv : ‖v‖ = ‖e‖ := by simp [v, he, EuclideanSpace.single, PiLp.norm_single]
  apply mixedMoment_rotate hs hF a (ℝ ∙ (v - e))ᗮ.reflection
  intro j x
  rw [h, componentTest_apply, map_smul, Submodule.reflection_sub hv]

/-- Positivity of the spin moments passes through the full Schwartz sums
by taking the finite-box limit at one fixed spacing. -/
theorem mixedMoment_component_nonneg (hp : HasPositiveSpinMoments ν)
    (hF : IsLatticeField (varianceUnit ν hg) F) (a : Spacing) (l : Fin n → Fin N)
    (hf : ∀ j x, 0 ≤ f j x) :
    0 ≤ mixedMoment (ν.map (F a)) (fun j => componentTest (l j) (f j)) := by
  rw [hF.mixedMoment_map]
  refine ge_of_tendsto (tendsto_cutoff_product hF a l f) (Eventually.of_forall fun S => ?_)
  unfold cutoff
  rw [integral_product_weightedSpin]
  refine Finset.sum_nonneg fun x _ => mul_nonneg (Finset.prod_nonneg fun j _ => ?_) (hp _ _ _)
  exact mul_nonneg (amplitude_pos hg (meshRadius_pos a)).le (hf _ _)

/-- The same nonnegativity for products with one fixed direction. -/
theorem mixedMoment_projection_nonneg (hs : IsSpinSymmetric ν) (hp : HasPositiveSpinMoments ν)
    (hF : IsLatticeField (varianceUnit ν hg) F) (a : Spacing) (he : ‖e‖ = 1)
    (h : ∀ j x, g j x = f j x • e) (hf : ∀ j x, 0 ≤ f j x) :
    0 ≤ mixedMoment (ν.map (F a)) g := by
  let i : Fin N := ⟨0, N.pos⟩
  rw [mixedMoment_eq_component hs hF a i he h]
  exact mixedMoment_component_nonneg hp hF a (fun _ => i) hf

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Ratio
end
