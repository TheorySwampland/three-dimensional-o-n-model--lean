module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order.Dark

/-! The mean time around the terminal site along chains with at least two marks from an arbitrary start weight. The heavy sites are paid by the exchange, and the other sites by the local mean time. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order

open MeasureTheory Filter
open Bridge Bridge.Chain Bridge.Chain.Marks
open Height.Wave (Space)
open State (Window)
open scoped ENNReal Topology

variable {ι : Type*} {𝒰 : Filter ι} {M : ι → Medium} {G f h κ φ ψ Ψ : Space → ℝ}
  {α s ρ₀ ρ₁ ρ δ C₀ η : ℝ} {l A B : List (Space → ℝ)} {σ τ : ∀ i, (M i).I → ℝ≥0∞} {K : ℝ≥0∞}

/-- The distance along chains with at least two marks is controlled by local starts. -/
theorem Start.miss_twice (hσ : Start 𝒰 M ρ σ) (H : Local 𝒰 M G C₀ α ρ₀ ρ) (hG : Regular G)
    (hα : 0 ≤ α) (hκ : Base κ ρ₁) (hφ : Window φ ρ₀) (hl : Windows l ρ₀) (hne : l ≠ [])
    (hh : Window h ρ₀) (h₀ : ρ₀ < s) (h₁ : s < ρ₁) (h₂ : ρ₁ < ρ) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ δ₁ : ℝ, 0 < δ₁ ∧ ∃ ε₁ : ℝ≥0∞, ε₁ ≠ 0 ∧ ∀ δ Ψ, δ ≤ δ₁ → ρ₀ + δ ≤ s → Focus G C₀ Ψ δ →
      Below 𝒰 (fun i => (M i).miss ((M i).spot κ) ((φ :: l).map (M i).mark) Ψ h (ENNReal.ofReal α))
        (fun _ => ε₁) →
      Below 𝒰 (fun i => (M i).miss ((M i).spot φ) (l.map (M i).mark) Ψ h (ENNReal.ofReal α))
        (fun _ => ε₁) →
      Below 𝒰 (fun i => (M i).miss (σ i) ((φ :: l).map (M i).mark) Ψ h (ENNReal.ofReal α))
        fun _ => ε := by
  obtain ⟨a,t,rfl⟩ := List.exists_cons_of_ne_nil hne
  have k₀ : ρ₀ ≤ ρ₁ := (h₀.trans h₁).le
  have k₁ : ρ₀ ≤ ρ := k₀.trans h₂.le
  have hκ' := hκ.mono h₂.le
  have hφρ := Window.mono hφ k₁
  have hφl : Windows (φ :: a :: t) ρ₀ := Windows.append (l := [φ]) (.single hφ) hl
  have hε₄ : ε/4 ≠ 0 := ENNReal.div_ne_zero.mpr ⟨hε,by simp⟩
  obtain ⟨K,hK,δ₂,hδ₂,hdark⟩ := hσ.miss_dark H hG hα hκ hφ hl hh h₀ h₁ h₂ hε₄
  obtain ⟨η,C,hη,hC,hn⟩ := hκ'.light_near (α := α) hG h₂.le
  have hCK : 4*(C*K) + 1 ≠ ⊤ := ENNReal.add_ne_top.mpr
    ⟨ENNReal.mul_ne_top (by simp) (ENNReal.mul_ne_top hC hK),ENNReal.one_ne_top⟩
  set e := ε/4/(4*(C*K)+1)
  have he : e ≠ 0 := ENNReal.div_ne_zero.mpr ⟨hε₄,hCK⟩
  have hee : (4*(C*K)+1) * e = ε/4 := ENNReal.mul_div_cancel (by simp) hCK
  have he₁ : e ≤ ε/4 := by
    rw [← hee]
    exact le_mul_of_one_le_left' le_add_self
  have he₂ : C*K*((e+e)+(e+e)) ≤ ε/4 := by
    rw [← hee]
    calc C*K*((e+e)+(e+e)) = 4*(C*K)*e := by ring
      _ ≤ _ := mul_le_mul_left le_self_add _
  obtain ⟨δ₃,hδ₃,hr₃⟩ := hσ.rare H hG hα hκ hφl hh h₀ h₁ h₂ e he
  obtain ⟨δ₄,hδ₄,hr₄⟩ := (H.start κ hκ'.window).rare H hG hα hκ hφl hh h₀ h₁ h₂ e he
  obtain ⟨δ₅,hδ₅,hr₅⟩ := (H.start φ hφρ).rare H hG hα hκ hl hh h₀ h₁ h₂ e he
  refine ⟨min (min δ₂ δ₃) (min δ₄ δ₅),lt_min (lt_min hδ₂ hδ₃) (lt_min hδ₄ hδ₅),e,he,
    fun δ Ψ hδ hδs hΨ hm₁ hm₂ => ?_⟩
  have d₂ := hdark δ Ψ (hδ.trans ((min_le_left _ _).trans (min_le_left _ _))) hδs hΨ
  have d₃ := hr₃ δ Ψ (hδ.trans ((min_le_left _ _).trans (min_le_right _ _))) hδs hΨ
  have d₄ := hr₄ δ Ψ (hδ.trans ((min_le_right _ _).trans (min_le_left _ _))) hδs hΨ
  have d₅ := hr₅ δ Ψ (hδ.trans ((min_le_right _ _).trans (min_le_right _ _))) hδs hΨ
  have hrev := (hl.mono k₁).reverse
  have f₁ := hσ.far_tagged H.flat hrev (List.reverse_ne_nil_iff.mpr hne) hφρ hh hκ'.window hη
    hδs (h₁.trans h₂) hΨ
  have f₂ := Below.zero_mul (C := ENNReal.ofReal α) ENNReal.ofReal_ne_top
    (hσ.far_behind H.flat hrev hφρ (Window.mono hh k₁) hκ'.window hκ'.window hη)
  have f₃ := f₁.zero_add f₂
  have hlight : Below 𝒰 (fun i => (M i).miss (σ i)
      ((M i).light (σ i) κ ρ₁ K φ :: (a :: t).map (M i).mark) Ψ h (ENNReal.ofReal α))
        fun _ => ε/4 + ε/4 := by
    have h₅ : Below 𝒰 (fun i => (M i).turn ((a :: t).map (M i).mark) [(M i).mark φ]
        ((M i).spot κ) Ψ h (ENNReal.ofReal α)) fun _ => e + e := by
      refine Below.trans (.of_le (.of_forall fun i => (M i).turn_miss.trans
        (add_le_add_right ((M i).pin_inner _ _ _ Ψ h) _))) (hm₁.add d₄)
    have h₆ : Below 𝒰 (fun i => (M i).turn ((a :: t).map (M i).mark) []
        ((M i).spot φ) Ψ h (ENNReal.ofReal α)) fun _ => e + e := by
      refine Below.trans (.of_le (.of_forall fun i => (M i).turn_miss_nil.trans
        (add_le_add_right ?_ _))) (hm₂.add d₅)
      simp only [List.map_cons,inner,List.sum_cons]
      exact le_self_add
    have h₇ : Below 𝒰 (fun i => (M i).turn ((a :: t).map (M i).mark)
        [(M i).light (σ i) κ ρ₁ K φ] (σ i) Ψ h (ENNReal.ofReal α)) fun _ => ε/4 := by
      refine Below.drop (b := fun _ => _) (.of_forall fun i => ?_) f₃ |>.trans
        (((h₅.add h₆).const_mul (ENNReal.mul_ne_top hC hK)).trans (.of_le (.of_forall fun _ => he₂)))
      have ht := (M i).turn_light (σ := σ i) (N := (a :: t).map (M i).mark) (G := G) (Ψ := Ψ) (h := h)
        (κ := κ) (φ := φ) (α := ENNReal.ofReal α) (α' := α) (ρ := ρ) (η := η) (s := ρ₁) (K := K)
        (C := C) (hn φ (Window.mono hφ k₀) (M i) (σ i) K)
      simpa only [List.map_reverse] using ht
    refine Below.trans (.of_le (.of_forall fun i => (M i).miss_turn.trans (add_le_add_right
      (((M i).pin_under (.cons ((M i).light_le _) .nil) (forall_refl _) Ψ h |> fun u => add_le_add u
        ((M i).pin_under .nil (.cons ((M i).light_le _) (forall_refl _)) Ψ h)).trans
          ((M i).pin_inner _ _ _ Ψ h)) _))) (h₇.add (d₃.trans (.of_le (.of_forall fun _ => he₁))))
  refine Below.trans (.of_le (.of_forall fun i => ?_)) ((hlight.add d₂).trans
    (.of_le (.of_forall fun _ => ?_)))
  · rw [List.map_cons,Medium.miss,Medium.miss,Medium.miss,← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun b _ => ?_
    rw [← mul_add,← final_first]
    simp only [(M i).light_dark,le_refl]
  · calc ε/4 + ε/4 + ε/4 ≤ 4 * (ε/4) := by
          rw [show 4 * (ε/4) = ε/4 + ε/4 + ε/4 + ε/4 by ring]
          exact le_self_add
      _ = ε := ENNReal.mul_div_cancel (by simp) (by simp)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order
end
