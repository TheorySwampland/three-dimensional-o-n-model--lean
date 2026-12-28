module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Band.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Variation.Test
import Mathlib.Tactic.Linarith

/-! A conditional comparison for two private endpoint channels.
The exterior channel is unchanged by the update. The interior
channel is tested against the same exterior value on both sides.
Only the marginal of each sample pays the exploration cost. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Band

open MeasureTheory ProbabilityTheory Filter
open Stress.Fixed Stress.Fixed.Construction.Mesh
open Root.Probe
open Gap.Report (Test)
open scoped ProbabilityTheory

variable {Λ U V : Type} [MeasurableSpace Λ] [MeasurableSpace U] [MeasurableSpace V]
    {D A O : Finset Site} {k : ℕ} {P : World Λ D} {ρ : Measure Λ} [IsProbabilityMeasure ρ]
    {W : Λ → ℝ} {d : ℝ} {l : Kernel Λ U} {r : Kernel Λ V}

private theorem product (ρ : Measure Λ) [IsProbabilityMeasure ρ]
    (l : Kernel Λ U) (r : Kernel Λ V) [IsMarkovKernel l] [IsMarkovKernel r] :
    (l ∥ₖ r) ∘ₘ (ρ.prod ρ) = (l ∘ₘ ρ).prod (r ∘ₘ ρ) := by
  rw [Measure.comp_eq_comp_const_apply, ← Kernel.prod_const,
    Kernel.parallelComp_comp_prod, Kernel.comp_const, Kernel.comp_const,
    Kernel.prod_const, Kernel.const_apply]

private theorem mix (ρ : Measure Λ) [IsProbabilityMeasure ρ]
    (L : Kernel Λ U) [IsMarkovKernel L] {g : U → ℝ} (hg : Test g 1) :
    (∫ u, g u ∂L ∘ₘ ρ) = ∫ σ, ∫ u, g u ∂L σ ∂ρ := by
  have he := Kernel.integral_comp (a := ()) (κ := Kernel.const Unit ρ) (η := L)
    (hg.integrable _)
  simpa only [Kernel.comp_const,Kernel.const_apply] using he

private theorem spread (h : Endpoints P ρ A l r) (hg : Guard D O A k)
    (hw : Test W d) (hp : ∀ σ, 0 ≤ W σ) (hc : Covers P O k W)
    (σ : Λ) {f : Λ → ℝ} (hf : Test f 1) (ha : P.toBlocks.uses A f) :
    P.mean D σ f - (∫ τ, f τ ∂ρ) ≤ 2 * Real.exp (-(decay*k)) *
      (O.card * Real.exp charge + P.mean D σ W + ∫ τ, W τ ∂ρ) := by
  have hi := (P.test D hf).integrable ρ
  have hj := (P.test D hw).integrable ρ
  have he := integral_mono ((integrable_const _).sub hi)
    (((integrable_const _).add hj).const_mul _)
    (fun τ => hg.compare P hw hp hc σ τ hf ha)
  rw [integral_sub' (integrable_const _) hi, integral_const_mul,
    integral_add' (integrable_const _) hj, integral_const, integral_const,
    probReal_univ, one_smul, one_smul] at he
  rwa [← h.stationary hf, ← h.stationary hw]

variable [IsMarkovKernel l] [IsMarkovKernel r]

theorem Endpoints.test (h : Endpoints P ρ A l r) (hg : Guard D O A k)
    (hw : Test W d) (hp : ∀ σ, 0 ≤ W σ) (hc : Covers P O k W)
    {g : U × V → ℝ} (ht : Test g 1) :
    (∫ u, g u ∂(l ×ₖ r) ∘ₘ ρ) - (∫ u, g u ∂(l ∘ₘ ρ).prod (r ∘ₘ ρ)) ≤
      2 * Real.exp (-(decay*k)) * (O.card * Real.exp charge + 2 * ∫ σ, W σ ∂ρ) := by
  let f (p : Λ × Λ) := ∫ u, g u ∂(l ∥ₖ r) p
  have hf : Test f 1 := ht.averaged (l ∥ₖ r)
  have hd : Test (fun σ => f (σ,σ)) 1 := hf.comp (measurable_id.prodMk measurable_id)
  have hi : Test (fun σ => ∫ τ, f (τ,σ) ∂ρ) 1 :=
    ⟨(hf.1.stronglyMeasurable.integral_prod_left' (μ := ρ)).measurable,fun σ =>
      (show Test (fun τ => f (τ,σ)) 1 from hf.comp measurable_prodMk_right).mean ρ⟩
  have eq (σ τ : Λ) : f (σ,τ) = ∫ u, g u ∂(l σ).prod (r τ) := by
    unfold f
    rw [Kernel.parallelComp_apply]
  have step : ∀ᵐ σ ∂ρ, P.mean D σ (fun τ => f (τ,τ)) - (∫ τ, f (τ,σ) ∂ρ) ≤
      2 * Real.exp (-(decay*k)) * (O.card * Real.exp charge + P.mean D σ W + ∫ τ, W τ ∂ρ) := by
    filter_upwards [h.far] with σ hσ
    have he : P.mean D σ (fun τ => f (τ,τ)) = P.mean D σ (fun τ => f (τ,σ)) := by
      refine integral_congr_ae (hσ.mono fun τ ht => ?_)
      change f (τ,τ) = f (τ,σ)
      rw [eq, eq, ht]
    rw [he]
    apply spread h hg hw hp hc σ (hf.comp measurable_prodMk_right)
    intro a b hab
    change f (a,σ) = f (b,σ)
    rw [eq, eq, h.near _ _ hab]
  have h₁ := (P.test D hd).integrable ρ
  have h₂ := (P.test D hw).integrable ρ
  have h₃ := (integrable_const (O.card * Real.exp charge)).add h₂
  have hm := integral_mono_ae (h₁.sub (hi.integrable ρ))
    ((h₃.add (integrable_const (∫ σ, W σ ∂ρ))).const_mul _) step
  rw [integral_sub' h₁ (hi.integrable ρ), integral_const_mul, integral_add' h₃ (integrable_const _),
    integral_add' (integrable_const _) h₂, integral_const, integral_const,
    probReal_univ, one_smul, one_smul] at hm
  change (∫ σ, P.mean D σ (fun τ => f (τ,τ)) ∂ρ) - (∫ σ, ∫ τ, f (τ,σ) ∂ρ ∂ρ) ≤
    2 * Real.exp (-(decay*k)) * (O.card * Real.exp charge +
      (∫ σ, P.mean D σ W ∂ρ) + ∫ σ, W σ ∂ρ) at hm
  rw [h.stationary hd,h.stationary hw] at hm
  rw [← product, mix ρ _ ht, mix (ρ.prod ρ) _ ht,
    show (fun σ => ∫ u, g u ∂(l ×ₖ r) σ) = fun σ => f (σ,σ) from
      funext fun σ => by rw [eq,Kernel.prod_apply],
    integral_prod_symm f (hf.integrable _), two_mul (∫ σ, W σ ∂ρ), ← add_assoc]
  exact hm

theorem Endpoints.variation (h : Endpoints P ρ A l r) (hg : Guard D O A k)
    (hw : Test W d) (hp : ∀ σ, 0 ≤ W σ) (hc : Covers P O k W) :
    tvDist ((l ×ₖ r) ∘ₘ ρ) ((l ∘ₘ ρ).prod (r ∘ₘ ρ)) ≤
      2 * Real.exp (-(decay*k)) * (O.card * Real.exp charge + 2 * ∫ σ, W σ ∂ρ) := by
  let κ := Kernel.const Unit ((l ×ₖ r) ∘ₘ ρ)
  let η := Kernel.const Unit ((l ∘ₘ ρ).prod (r ∘ₘ ρ))
  have : IsFiniteKernel κ := by unfold κ; infer_instance
  have : IsFiniteKernel η := by unfold η; infer_instance
  refine (Height.Variation.sign_eq κ η ()).trans_le ?_
  exact h.test hg hw hp hc ((Height.Variation.sign_test κ η).comp measurable_prodMk_left)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Band
end
