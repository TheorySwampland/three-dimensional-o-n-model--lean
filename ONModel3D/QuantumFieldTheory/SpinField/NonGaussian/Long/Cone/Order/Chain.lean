module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order.Forward

/-! The limits of all ordered readings. Every mark after the first one contributes the constant α and one potential, so local starts have explicit limits and an arbitrary start weight is determined by its first mark. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order

open MeasureTheory Filter
open Bridge Bridge.Chain
open Height.Wave (Space)
open State (Window)
open scoped ENNReal Topology

variable {ι : Type*} {𝒰 : Filter ι} {M : ι → Medium} {G f h κ κ₀ φ ψ : Space → ℝ}
  {α s ρ₀ ρ₁ ρ δ C₀ : ℝ} {l m : List (Space → ℝ)} {σ τ : ∀ i, (M i).I → ℝ≥0∞}

/-- The terminal window f after potentials through all windows of the list. -/
def wave (G : Space → ℝ) (l : List (Space → ℝ)) (f : Space → ℝ) : Space → ℝ :=
  l.foldr (fun φ F x => φ x * pot G F x) f

theorem wave_append (G : Space → ℝ) (l : List (Space → ℝ)) (φ f : Space → ℝ) :
    wave G (l ++ [φ]) f = wave G l fun x => φ x * pot G f x := List.foldr_append

theorem Regular.step_window (hG : Regular G) (hφ : Window φ ρ) (hf : Window f ρ₀) :
    Window (fun x => φ x * pot G f x) ρ :=
  Window.mul hφ (hG.pot_continuous hf.continuous (Window.compact hf)) (hG.pot_nonneg hf.nonneg)

theorem Regular.wave_window (hG : Regular G) (hl : Windows l ρ) (hf : Window f ρ) :
    Window (wave G l f) ρ := by
  induction l with
  | nil => exact hf
  | cons φ l ih =>
    exact hG.step_window (hl φ List.mem_cons_self) (ih fun ψ hψ => hl ψ (List.mem_cons_of_mem _ hψ))

/-- One mark before the window f, for a start weight with the recursion. -/
theorem step_level {L : ι → ℝ≥0∞} (hσ : Start 𝒰 M ρ σ) (hM : Flat 𝒰 M G α ρ) (hG : Regular G)
    (hα : 0 ≤ α) (hκ : Base κ ρ) (hl : Windows l ρ) (hφ : Window φ ρ) (hf : Window f ρ)
    (h : Below 𝒰 L (fun i => (M i).read (σ i) (l ++ [ratio G κ fun x => φ x * pot G f x]) κ) ∧
      Below 𝒰 (fun i => (M i).read (σ i) (l ++ [ratio G κ fun x => φ x * pot G f x]) κ) L) :
    Below 𝒰 (fun i => (M i).read (σ i) (l ++ [φ]) f) L ∧
      Below 𝒰 L fun i => (M i).read (σ i) (l ++ [φ]) f := by
  have hs := hσ.swap hM hG hα hκ hl hφ hf fun i => .refl (M i) l
  simp only [trade_ratio] at hs
  simp only [Medium.read,List.map_append,List.map_cons,List.map_nil] at h ⊢
  exact ⟨hs.1.trans h.2,h.1.trans hs.2⟩

/-- The limits of all ordered readings for local starts. -/
theorem Local.limit (H : Local 𝒰 M G C₀ α ρ₀ ρ) (hG : Regular G) (hα : 0 ≤ α) (hκ : Base κ ρ)
    (hκ₀ : Window κ₀ ρ) (hl : Windows l ρ₀) (hf : Window f ρ₀) (hρ : ρ₀ < ρ) :
    Tendsto (fun i => (M i).read ((M i).spot κ₀) l f) 𝒰
      (𝓝 (ENNReal.ofReal (α^l.length * ∫ x, κ₀ x * pot G (wave G l f) x))) := by
  induction l using List.reverseRecOn generalizing f with
  | nil =>
    simpa only [List.length_nil,pow_zero,one_mul,wave,List.foldr_nil] using
      H.flat.plain hG hκ₀ (Window.mono hf hρ.le)
  | append_singleton l φ ih =>
    have hl' : Windows l ρ₀ := fun ψ hψ => hl ψ (List.mem_append_left _ hψ)
    have hφ : Window φ ρ₀ := hl φ (List.mem_append_right _ (List.mem_singleton_self φ))
    have hw := hG.step_window hφ hf
    have hk := step_level (H.start κ₀ hκ₀) H.flat hG hα hκ (hl'.mono hρ.le) (Window.mono hφ hρ.le)
      (Window.mono hf hρ.le) (H.recursion hG hα hκ hκ₀ hl' hw hρ)
    have ht := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal α) (ih hl' hw)
      (.inr ENNReal.ofReal_ne_top)
    rw [← ENNReal.ofReal_mul hα,← mul_assoc,← pow_succ'] at ht
    rw [wave_append,List.length_append,List.length_singleton]
    exact hk.1.tendsto ENNReal.ofReal_ne_top hk.2 ht

/-- An arbitrary start weight is determined by its first mark. -/
theorem Start.level (hσ : Start 𝒰 M ρ σ) (H : Local 𝒰 M G C₀ α ρ₀ ρ) (hG : Regular G)
    (hα : 0 ≤ α) (hκ : Base κ ρ₁) (hφ : Window φ ρ₀) (hl : Windows l ρ₀) (hf : Window f ρ₀)
    (h₀ : ρ₀ < ρ₁) (h₂ : ρ₁ < ρ) :
    Below 𝒰 (fun i => (M i).read (σ i) (φ :: l) f) (fun i => ENNReal.ofReal (α^l.length) *
        (M i).read (σ i) [ratio G κ fun x => φ x * pot G (wave G l f) x] κ) ∧
      Below 𝒰 (fun i => ENNReal.ofReal (α^l.length) *
        (M i).read (σ i) [ratio G κ fun x => φ x * pot G (wave G l f) x] κ)
        fun i => (M i).read (σ i) (φ :: l) f := by
  have k₁ : ρ₀ ≤ ρ := (h₀.trans h₂).le
  have hκ' := hκ.mono h₂.le
  induction l using List.reverseRecOn generalizing f with
  | nil =>
    simpa only [List.length_nil,pow_zero,ENNReal.ofReal_one,one_mul,wave,List.foldr_nil,
      List.nil_append] using step_level (l := []) hσ H.flat hG hα hκ' .nil (Window.mono hφ k₁)
        (Window.mono hf k₁) ⟨.refl _,.refl _⟩
  | append_singleton l ψ ih =>
    have hl' : Windows l ρ₀ := fun χ hχ => hl χ (List.mem_append_left _ hχ)
    have hψ : Window ψ ρ₀ := hl ψ (List.mem_append_right _ (List.mem_singleton_self ψ))
    have hw := hG.step_window hψ hf
    have hφl : Windows (φ :: l) ρ₀ := Windows.append (l := [φ]) (.single hφ) hl'
    have hk := step_level hσ H.flat hG hα hκ' (hφl.mono k₁) (Window.mono hψ k₁)
      (Window.mono hf k₁) (hσ.forward H hG hα hκ hφl (List.cons_ne_nil _ _) hw h₀ h₂)
    have hi := ih hl' hw
    rw [wave_append,List.length_append,List.length_singleton]
    have he : (fun i => ENNReal.ofReal (α^(l.length+1)) * (M i).read (σ i)
        [ratio G κ fun x => φ x * pot G (wave G l fun x => ψ x * pot G f x) x] κ) =
        fun i => ENNReal.ofReal α * (ENNReal.ofReal (α^l.length) * (M i).read (σ i)
          [ratio G κ fun x => φ x * pot G (wave G l fun x => ψ x * pot G f x) x] κ) := by
      funext i
      rw [← mul_assoc,← ENNReal.ofReal_mul hα,← pow_succ']
    rw [he]
    exact ⟨hk.1.trans (hi.1.const_mul ENNReal.ofReal_ne_top),
      (hi.2.const_mul ENNReal.ofReal_ne_top).trans hk.2⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order
end
