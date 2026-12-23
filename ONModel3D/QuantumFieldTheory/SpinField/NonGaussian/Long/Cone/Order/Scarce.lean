module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order.Weak

/-! Marks near the terminal site which precede another mark vanish for every start weight. The bound at the heavy sites is uniform in the small window, so the domination constant is fixed before the small window is chosen. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order

open MeasureTheory Filter
open Bridge Bridge.Chain
open Height.Wave (Space)
open State (Window)
open scoped ENNReal Topology

variable {ι : Type*} {𝒰 : Filter ι} {M : ι → Medium} {G f h κ φ ψ Ψ : Space → ℝ}
  {α s ρ₀ ρ₁ ρ δ C₀ : ℝ} {l A B : List (Space → ℝ)} {σ τ : ∀ i, (M i).I → ℝ≥0∞} {K : ℝ≥0∞}

/-- The part of a chain with a heavy first mark, summed over the fine partition. The weights X p lie
below the windows w p, and their sum lies below a fixed chain with a heavy first mark. -/
theorem Start.dark_cells (hσ : Start 𝒰 M ρ σ) (hM : Flat 𝒰 M G α ρ) (hG : Regular G) (hα : 0 ≤ α)
    (hκ : Base κ ρ) (hr : ρ₁ < ρ) (hφ : Window φ ρ) (hh : Window h ρ₀) (h₀ : ρ₀ ≤ ρ)
    (hψ : Window ψ ρ) (hB : Windows B ρ) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ K₀ : ℝ≥0∞, K₀ ≠ ⊤ ∧ ∀ K, K₀ ≤ K → K ≠ ⊤ → ∀ (T : Finset Space) (w : Space → List (Space → ℝ))
      (X : Space → ∀ i, List ((M i).I → ℝ≥0∞)) (δ Ψ), Focus G C₀ Ψ δ →
      (∀ p ∈ T, Windows (w p) ρ) → (∀ p i, (M i).Under (X p i) (w p)) →
      (∀ i, ∑ p ∈ T, (M i).tell (σ i) (X p i ++ [(M i).mark φ]) κ ≤
        (M i).tell (σ i) ((M i).dark (σ i) κ ρ₁ K ψ :: (B ++ [φ]).map (M i).mark) κ) →
      Below 𝒰 (fun i => ∑ p ∈ T, (M i).tell (σ i) (X p i ++ [(M i).mark φ])
        fun b => h b * Ψ (p-b)) fun _ => ε := by
  obtain ⟨H,hH,hb⟩ := Window.bounded hh
  obtain ⟨c,hc,hcl⟩ := hG.pot_lower hκ.window hκ.mass ρ
  set m := H*(|C₀|+1)/c
  have hm : 0 < m := by positivity
  have hm' : ENNReal.ofReal m ≠ 0 := (ENNReal.ofReal_pos.mpr hm).ne'
  obtain ⟨K₀,hK₀,hk⟩ := hσ.dark_small hκ.window hr (hB.append (.single hφ)) hψ hκ.window
    (ε := ε/ENNReal.ofReal m) (ENNReal.div_ne_zero.mpr ⟨hε,ENNReal.ofReal_ne_top⟩)
  refine ⟨K₀,hK₀,fun K hK ht T w X δ Ψ hΨ hw hX hs => ?_⟩
  have hhp (p : Space) : Window (fun b => h b * Ψ (p-b)) ρ :=
    Window.mul (Window.mono hh h₀) (hΨ.window.continuous.comp (continuous_const.sub continuous_id))
      fun _ => hΨ.window.nonneg _
  refine (Below.sum T fun p hp => hσ.fade hM hG hα hκ (hw p hp) hφ (hhp p) hm.le (fun x hx => ?_)
    (hX p)).trans (.of_le ?_)
  · calc pot G (fun b => h b * Ψ (p-b)) x ≤ H * C₀ := hΨ.cap_product hG hh hb p x
      _ ≤ H * (|C₀|+1) := by
        gcongr
        linarith only [le_abs_self C₀]
      _ = m*c := by simp only [m]; field_simp
      _ ≤ m * pot G κ x := by gcongr; exact hcl x hx
  · filter_upwards [hk K hK ht] with i hi
    rw [← Finset.mul_sum]
    exact (mul_le_mul_right ((hs i).trans hi) _).trans_eq
      (ENNReal.mul_div_cancel hm' ENNReal.ofReal_ne_top)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order
end
