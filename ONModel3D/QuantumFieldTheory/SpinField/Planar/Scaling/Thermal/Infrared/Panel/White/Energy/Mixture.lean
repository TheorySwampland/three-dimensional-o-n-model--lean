module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Energy.Charge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Compare.Point

/-! One thermal child can be replaced by a probabilistic choice
between an answer and the parent record, with an integrated loss. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Energy

open MeasureTheory StatisticalMechanics
open Stress.Fixed.Gap.Report (Test)
open Equator.Window.Ramp.Budget.Trial.Relay
open scoped Real
local notation "Ω" => SpinConfiguration 2

def multiplier (Z u r : ℝ) (k : ℕ) :=
  1024*(8*Z^2+2)/(u*r)^(k-1)

theorem mixture {β θ r a c Z u : ℝ} {D L A C : Finset Site} {ν : ProbabilityMeasure Ω}
    {f E : Ω → ℝ} {m v : Ω → Fin 2 → ℝ} (μ : Measure Ω) [IsFiniteMeasure μ]
    (hu : Stable β D μ) (hν : ResamplesWindow β A ν) (ha : A ⊆ D)
    (hl : Disjoint L D) (hc : neighborhood D \ D ⊆ C)
    (hf : Test f 1) (hof : DependsOn f (D : Set Site)ᶜ)
    (hm : ∀ i, Continuous fun σ => m σ i) (hb : ∀ i, Test (fun σ => θ * m σ i) 1)
    (ho : ∀ i, DependsOn (fun σ => θ * m σ i) (C : Set Site))
    (hE : Continuous E) (hE' : ∀ σ, 0 ≤ E σ)
    (hv : ∀ i, Continuous fun σ => v σ i) (hv' : ∀ σ i, |v σ i| ≤ 1)
    (ha' : 0 < a) (hc' : 0 ≤ c) (hθ : 0 < θ) (hθ' : θ ≤ 1) (hZ : 0 ≤ Z)
    (hs : 128*c ≤ θ*a) (he : ∀ σ i, |m σ i - a*v σ i| ≤ Z*√(E σ))
    (hw : ∀ y i, |wire β ν D A y i| ≤ c) (hc'' : c ≤ 1/4)
    (hdist : ∀ σ, loss (base ν A) (channel β ν D A σ) (model β ν D A (v σ)) ≤ E σ)
    (hr : r ∈ Set.Ioc (0:ℝ) (1/2)) (hu₀ : 0 < u) (hsmall : 256*(8*Z^2+2)*u ≤ 1)
    (k : ℕ) (hk : 2 ≤ k) :
    benefit μ (L ∪ A) f ≤
      (1-r) * (∑ y : Answer.Bit, benefit (Answer.weight μ m θ y) L f) +
        r * benefit μ (L ∪ C) f + multiplier Z u r k * (∫ σ, E σ^k ∂μ) := by
  refine charge μ hu hν ha hl hc hf hof hm hb ho (hr.2.trans (by norm_num))
    ((hE.pow k).integrable_of_hasCompactSupport (.of_compactSpace _)) ?_
  let g := residual μ L (L ∪ C) f
  let q := residual μ L (L ∪ A) f
  let μ₀ : ProbabilityMeasure (Pattern 2 A) := ⟨base ν A,inferInstance⟩
  have hg : Test g 2 := residual_test μ _ _ hf
  have hq : Test q 2 := residual_test μ _ _ hf
  filter_upwards [centered μ (show L ⊆ L ∪ C from Finset.subset_union_left) hf,
    conditional_score μ hν ha hl hq (residual_local μ L A f) g] with σ h₁ h₂
  rw [h₂]
  exact Compare.Point.bound (ν := μ₀) (ρ := posterior μ L σ)
    (p := channel β ν D A) (v := v) (m := m) (w := wire β ν D A)
    (u := fun y => q (fillRegion A σ y)) hg.1 hg.2 h₁ hE hE' hv hm ha' hc'
    hθ hθ' hZ hs he (continuous_wire _ _ _ _) hw hc'' hv'
    (LayerBridge.Exterior.continuous_ratio β D A ν) (fun x y => (channel_pos _ _ _ _ x y).le)
    hdist (hq.1.comp (continuous_fill A σ).measurable) (fun y => hq.2 _)
    hr hu₀ hsmall k hk

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Energy
end
