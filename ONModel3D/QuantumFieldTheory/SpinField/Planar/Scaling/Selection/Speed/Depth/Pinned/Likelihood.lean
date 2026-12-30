module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.Layer.Ratio
import Mathlib.Tactic.FieldSimp

/-! The conditional density of some spins given all spins off a region.
A competing density of the same spins, computed from the spins off the
region only, has mean likelihood ratio at most one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Pinned

open MeasureTheory StatisticalMechanics NonGaussian
open LayerBridge.Exterior (read continuous_read updates_kernel)
open LayerBridge.Surface (InRegion updates_iff)
open Stress.Fixed.Construction.Displacement.Report.Layer
local notation "Ω" => SpinConfiguration 2

variable {V N U : Finset Site} {σ τ : Ω} {μ : ProbabilityMeasure Ω} {g : Ω → ℝ}

/-- Density of the spins on U given the spins off V. The spins on V outside U
are integrated. -/
def cond (V U : Finset Site) (σ : Ω) : ℝ := density V σ / density (V \ U) σ

theorem cond_pos (V U : Finset Site) (σ : Ω) : 0 < cond V U σ :=
  div_pos (density_pos _ _) (density_pos _ _)

theorem continuous_cond (V U : Finset Site) : Continuous (cond V U) :=
  (continuous_density V).div (continuous_density _) fun _ => (density_pos _ _).ne'

theorem cond_eq (h : U ⊆ V) (σ : Ω) :
    cond V U σ = windowDensity 2 U (betaChi,updateLaw betaChi V σ) (read U σ) := density_ratio h σ

theorem update_congr (h : ∀ x ∉ V, σ x = τ x) : updateLaw betaChi V σ = updateLaw betaChi V τ := by
  have he : fillRegion V τ (read V σ) = σ := by
    funext x
    by_cases hx : x ∈ V
    · simp only [fillRegion,dite_eq_left hx]
      rfl
    · simp only [fillRegion,dite_eq_right hx,h x hx]
  rw [← he]
  exact update_fill (Finset.Subset.refl V) τ _

/-- A density in the spins on U which does not read the other spins of N. -/
structure Normal (N U : Finset Site) (g : Ω → ℝ) : Prop where
  continuous : Continuous g
  nonneg : ∀ σ, 0 ≤ g σ
  known : DependsOn g {x | x ∉ N \ U}
  mass : ∀ σ, (∫ ξ, g (fillRegion U σ ξ) ∂reference 2 U) ≤ 1

theorem cond_known (h : U ⊆ V) : DependsOn (cond V U) {x | x ∉ V \ U} := by
  intro σ τ hx
  have hl : updateLaw betaChi V σ = updateLaw betaChi V τ :=
    update_congr fun x hv => hx x fun hh => hv (Finset.mem_sdiff.mp hh).1
  have hr : read U σ = read U τ := funext fun x => hx x.val fun hh => (Finset.mem_sdiff.mp hh).2 x.property
  rw [cond_eq h,cond_eq h,hl,hr]

theorem normal_cond (h : U ⊆ V) (hN : N ⊆ V) : Normal N U (cond V U) := by
  refine ⟨continuous_cond V U,fun σ => (cond_pos V U σ).le,(cond_known h).mono ?_,fun σ => ?_⟩
  · intro x (hx : x ∉ V \ U)
    exact fun hh => hx (Finset.sdiff_subset_sdiff hN (Finset.Subset.refl U) hh)
  simp only [cond_eq h,update_fill h,fill_read]
  exact (integral_windowDensity_one (updates_kernel betaChi h σ).window).le

theorem Normal.mean (hg : Normal N U g) (hU : U ⊆ N) (hμ : InRegion betaChi N μ) :
    (∫ σ, g σ / cond N U σ ∂μ.toMeasure) ≤ 1 := by
  let F : C(Ω,ℝ) := ⟨fun σ => g σ / cond N U σ,
    hg.continuous.div (continuous_cond N U) fun σ => (cond_pos N U σ).ne'⟩
  have hp (σ : Ω) : (∫ τ, F τ ∂(updateLaw betaChi N σ).toMeasure) ≤ 1 := by
    let w := windowDensity 2 U (betaChi,updateLaw betaChi N σ)
    have hw (ξ) : 0 < w ξ := windowDensity_pos _ _ _
    let G : C(Pattern 2 U,ℝ) := ⟨fun ξ => g (fillRegion U σ ξ) / w ξ,
      (hg.continuous.comp (continuous_fill U σ)).div w.continuous fun ξ => (hw ξ).ne'⟩
    have he : (∫ τ, F τ ∂(updateLaw betaChi N σ).toMeasure) =
        ∫ τ, observe G τ ∂(updateLaw betaChi N σ).toMeasure := by
      rw [integral_updateLaw,integral_updateLaw]
      refine congrArg (finiteExpectation (N := 2) betaChi N fun x => (σ x).val) (funext fun η => ?_)
      let τ := fillRegion N σ η
      change g τ / cond N U τ = g (fillRegion U σ (read U τ)) / w (read U τ)
      have h₁ : cond N U τ = w (read U τ) := by
        rw [cond_eq hU,update_fill (Finset.Subset.refl N)]
      have h₂ : g τ = g (fillRegion U σ (read U τ)) := by
        refine hg.known fun x hx => ?_
        by_cases hu : x ∈ U
        · simp only [fillRegion,dite_eq_left hu]
          rfl
        · have hn : x ∉ N := fun hn => hx (Finset.mem_sdiff.mpr ⟨hn,hu⟩)
          simp only [τ,fillRegion,dite_eq_right hu,dite_eq_right hn]
      rw [h₁,← h₂]
    rw [he,integral_windowDensity (updates_kernel betaChi hU σ).window G]
    refine (le_of_eq (integral_congr_ae (.of_forall fun ξ => ?_))).trans (hg.mass σ)
    exact div_mul_cancel₀ _ (hw ξ).ne'
  change (∫ σ, F σ ∂μ.toMeasure) ≤ 1
  rw [updates_iff.mp (hμ N (Finset.Subset.refl N)) F]
  have hc : Continuous fun σ => resample betaChi N F σ := continuous_resample betaChi N F
  refine (integral_mono (hc.integrable_of_hasCompactSupport (.of_compactSpace _))
    (integrable_const (1:ℝ)) fun σ => ?_).trans_eq (by simp)
  exact (integral_updateLaw betaChi N σ F).symm.trans_le (hp σ)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Pinned
