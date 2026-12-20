module

public import ONModel3D.StatisticalMechanics.LayerBridge.Patch.Amplitude

/-! The ordered squared amplitudes restricted to the observed coordinates,
os/vector/patch.md, lines 22–35, inequality (2). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Patch

open MeasureTheory
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
open scoped unitInterval

variable {A D Λ : Finset Site} {β : ℝ} {ρ : Site → ℝ}

def bias (β : ℝ) (D : Finset Site) (ρ : Site → ℝ) (i : ↥D) : ℝ :=
  ∫ x, balance (x i) ∂(squareLaw β D ρ).toMeasure

theorem continuous_bias (β : ℝ) (D : Finset Site) (i : ↥D) :
    Continuous (fun ρ => bias β D ρ i) := by
  let f : C(↥D → I, ℝ) := ⟨_, continuous_balance.comp (continuous_apply i)⟩
  exact (ProbabilityMeasure.continuous_integral_continuousMap f).comp (continuous_squareLaw β D)

theorem abs_bias (β : ℝ) (D : Finset Site) (ρ : Site → ℝ) (i : ↥D) :
    |bias β D ρ i| ≤ 1 := by
  rw [bias, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C := 1) ?_).trans_eq (by simp)
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_le]
  constructor
  · simpa [balance] using monotone_balance (show (0 : I) ≤ x i from (x i).property.1)
  · simpa [balance] using monotone_balance (show x i ≤ (1 : I) from (x i).property.2)

theorem bias_mono (h : D ⊆ Λ) (hβ : 0 ≤ β) (hρ : 0 ≤ ρ) (i : ↥D) :
    bias β Λ ρ ⟨i.val, h i.property⟩ ≤ bias β D ρ i :=
  integral_squareLaw_mono h hβ hρ ⟨fun x => balance (x i),
    continuous_balance.comp (continuous_apply i)⟩ (fun _ _ hx => monotone_balance (hx i))

theorem abs_integral_read_sub_le (h : A ⊆ D) (g : D ⊆ Λ) (hβ : 0 ≤ β) (hρ : 0 ≤ ρ)
    (c : ↥A → ℝ) (hc : ∀ i, 0 ≤ c i) (G : C(↥A → I, ℝ))
    (hG : ∀ i (x y : ↥A → I), (∀ j, j ≠ i → x j = y j) →
      |G x - G y| ≤ c i * |balance (x i) - balance (y i)|) :
    |(∫ x, G (Amplitude.read h x) ∂(squareLaw β D ρ).toMeasure) -
      (∫ x, G (Amplitude.read (h.trans g) x) ∂(squareLaw β Λ ρ).toMeasure)| ≤
      ∑ i, c i * (bias β D ρ ⟨i.val, h i.property⟩ -
        bias β Λ ρ ⟨i.val, g (h i.property)⟩) := by
  let P {T : Finset Site} (u : A ⊆ T) : ProbabilityMeasure (↥A → I) :=
    (squareLaw β T ρ).map (Amplitude.read u)
  have hmap {T : Finset Site} (u : A ⊆ T) {f : (↥A → I) → ℝ} (hf : Continuous f) :
      (∫ x, f x ∂(P u).toMeasure) = ∫ x, f (Amplitude.read u x) ∂(squareLaw β T ρ).toMeasure :=
    integral_map (Amplitude.continuous_read u).measurable.aemeasurable hf.aestronglyMeasurable
  have hm (F : C(↥A → I, ℝ)) (hf : Monotone F) :
      (∫ x, F x ∂(P (h.trans g)).toMeasure) ≤ ∫ x, F x ∂(P h).toMeasure := by
    rw [hmap _ F.continuous, hmap _ F.continuous]
    exact integral_squareLaw_mono g hβ hρ (F.comp ⟨_, Amplitude.continuous_read h⟩)
      (fun _ _ hx => hf (fun i => hx ⟨i.val, h i.property⟩))
  have hb {T : Finset Site} (u : A ⊆ T) (i : ↥A) :
      (∫ x, balance (x i) ∂(P u).toMeasure) = bias β T ρ ⟨i.val, u i.property⟩ :=
    hmap u (continuous_balance.comp (continuous_apply i))
  simpa only [hmap _ G.continuous, hb] using
    abs_integral_sub_le (P h).toMeasure (P (h.trans g)).toMeasure c hc G hG hm

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Patch
end
