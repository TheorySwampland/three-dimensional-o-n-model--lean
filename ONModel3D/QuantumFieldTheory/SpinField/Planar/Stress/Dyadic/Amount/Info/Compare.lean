module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Info.Mark

/-!
# Comparing a conditional block with its local reference

For every history the already exposed blocks inside the neighborhood
form one of the pin sets. Their true spins enter the reference law.
Taking expectations uses the Gibbs tower for the original posterior.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Block

open MeasureTheory ProbabilityTheory Critical NonGaussian Filter StatisticalMechanics
open StatisticalMechanics.LayerBridge.Exterior (read continuous_read)
open Gap.Report (Test)
open Posterior

variable {c v : Site} {L : ℕ} {I K : Type} [Fintype I] [Fintype K]
    {S : I × Fin 2 → Observable} {hS : ∀ i, Measurable (S i)} {y : I × Fin 2 → ℝ}
    {T : K × Fin 2 → Observable} {hT : ∀ i, Measurable (T i)} {z : K × Fin 2 → ℝ}
    {V J : Finset Site} {f : Observable} {D : ℝ}

/-- The retained reports give exactly the same local update. This is
also allowed when the two tables have different index types. -/
def Same (c : Site) (L : ℕ) (S : I × Fin 2 → Observable)
    (hS : ∀ i, Measurable (S i)) (y : I × Fin 2 → ℝ) (v : Site)
    (T : K × Fin 2 → Observable) (hT : ∀ i, Measurable (T i)) (z : K × Fin 2 → ℝ) : Prop :=
  ∀ J ∈ pinsets v, pinned c L S hS y v J = pinned c L T hT z v J

theorem tile_compare (hf : Test f D) (hd : DependsOn f (tile c L v : Set Site))
    (T : K × Fin 2 → Observable) (hT : ∀ i, Measurable (T i))
    (z : K × Fin 2 → ℝ) (J : Finset Site) (σ : SpinConfiguration 2) :
    |(∫ τ, f τ ∂(pinned c L T hT z v J σ).toMeasure) -
      (∫ τ, f τ ∂(reference c L T hT z v J σ).toMeasure)| ≤
        D * localGap c L T hT z v J σ := by
  let B := tile c L v
  let g : Pattern 2 B → ℝ := f ∘ fillRegion B (exterior 0)
  have hg : Test g D := hf.comp (continuous_fill B (exterior 0)).measurable
  have he (μ : Grid.Law) :
      (∫ τ, f τ ∂μ.toMeasure) = ∫ b, g b ∂μ.toMeasure.map (read B) := by
    rw [integral_map_of_stronglyMeasurable (continuous_read B).measurable hg.1.stronglyMeasurable]
    exact integral_congr_ae (.of_forall fun τ => hd fun i hi => by
      change τ i = fillRegion B (exterior 0) (read B τ) i
      rw [fillRegion,dite_eq_left (show i ∈ B from hi)]
      rfl)
  rw [he,he]
  exact hg.variation

def hidden (v : Site) (V : Finset Site) := move v (box 3) \ V

theorem hidden_mem (hv : v ∈ V) : hidden v V ∈ pinsets v :=
  mem_pinsets.mpr ⟨Finset.sdiff_subset,fun h => (Finset.mem_sdiff.mp h).2 hv⟩

theorem hidden_agree {σ τ : SpinConfiguration 2}
    (he : ∀ u ∉ V, ‖u-v‖ ≤ 3 → (spins c L).agree u σ τ) :
    ∀ i ∈ region c L (hidden v V), σ i = τ i := by
  intro i hi
  obtain ⟨h₁,h₂⟩ := Finset.mem_sdiff.mp (mem_region.mp hi)
  exact he _ h₂ (by simpa using (mem_move_box ..).mp h₁) i (index_mem c L i)

theorem free_hidden (c : Site) (L : ℕ) (v : Site) (V : Finset Site) :
    ball c L v 3 \ region c L (hidden v V) =
      region c L (move v (box 3) ∩ V) := by
  rw [free_eq]
  congr 1
  ext i
  simp only [hidden,Finset.mem_sdiff,Finset.mem_inter]
  tauto

theorem Same.compare (h : Same c L S hS y v T hT z) (hv : v ∈ V)
    (hf : Test f D) (hd : DependsOn f (tile c L v : Set Site))
    (σ : SpinConfiguration 2) :
    |(∫ τ, f τ ∂(conditional c L S hS y V σ).toMeasure) -
      (∫ τ, f τ ∂(reference c L T hT z v (hidden v V) σ).toMeasure)| ≤
      D * (2 * ∫ τ, mark c L T hT z v τ ∂(conditional c L S hS y V σ).toMeasure) := by
  let J := hidden v V
  let U := move v (box 3) ∩ V
  let μ := conditional c L S hS y V σ
  let a := ∫ τ, f τ ∂(reference c L T hT z v J σ).toMeasure
  let F := fun τ => ∫ ω, f ω ∂(conditional c L S hS y U τ).toMeasure
  have hJ := hidden_mem hv
  have hF : Test F D := conditioned.test S hS y (region c L U) hf
  have ht : (∫ τ, F τ ∂μ.toMeasure) = ∫ τ, f τ ∂μ.toMeasure :=
    conditioned.tower S hS y (region_mono Finset.inter_subset_right) σ hf
  have hm := (mark_test c L T hT z v).integrable μ.toMeasure
  have hD : 0 ≤ D := (abs_nonneg _).trans (hf.2 σ)
  have he : ∀ᵐ τ ∂μ.toMeasure, |F τ - a| ≤ D * (2 * mark c L T hT z v τ) := by
    filter_upwards [conditioned.fixed S hS y (region c L V) σ] with τ hτ
    have href : reference c L T hT z v J τ = reference c L T hT z v J σ :=
      reference_depends T hT z c L v J (fun i hi => hτ i fun hh =>
        (Finset.mem_sdiff.mp (mem_region.mp hi)).2 (mem_region.mp hh))
    have hp : pinned c L T hT z v J τ = conditional c L S hS y U τ := by
      rw [← h J hJ,pinned,free_hidden]
      rfl
    have hb := tile_compare hf hd T hT z J τ
    rw [href,hp] at hb
    exact hb.trans (mul_le_mul_of_nonneg_left (mark_ge c L T hT z v hJ τ) hD)
  have h₁ := integral_mono_ae (((hF.integrable μ.toMeasure).sub (integrable_const a)).abs)
    ((hm.const_mul 2).const_mul D) he
  have h₂ : |∫ τ, F τ - a ∂μ.toMeasure| ≤
      ∫ τ, D * (2 * mark c L T hT z v τ) ∂μ.toMeasure :=
    abs_integral_le_integral_abs.trans h₁
  rw [integral_sub (hF.integrable _) (integrable_const _),ht,integral_const,probReal_univ,
    one_smul,integral_const_mul,integral_const_mul] at h₂
  exact h₂

theorem Same.probe (h : Same c L S hS y v T hT z) (hv : v ∈ V)
    {σ τ : SpinConfiguration 2}
    (he : ∀ u ∉ V, ‖u-v‖ ≤ 3 → (spins c L).agree u σ τ)
    (hf : Test f D) (hd : DependsOn f (tile c L v : Set Site)) :
    (∫ x, f x ∂(conditional c L S hS y V σ).toMeasure) -
      (∫ x, f x ∂(conditional c L S hS y V τ).toMeasure) ≤
      D * (2 * ((∫ x, mark c L T hT z v x ∂(conditional c L S hS y V σ).toMeasure) +
        ∫ x, mark c L T hT z v x ∂(conditional c L S hS y V τ).toMeasure)) := by
  have h₁ := (le_abs_self _).trans (h.compare hv hf hd σ)
  have h₂ := (neg_le_abs _).trans (h.compare hv hf hd τ)
  rw [reference_depends T hT z c L v (hidden v V) (hidden_agree he)] at h₁
  linarith

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Block
end
