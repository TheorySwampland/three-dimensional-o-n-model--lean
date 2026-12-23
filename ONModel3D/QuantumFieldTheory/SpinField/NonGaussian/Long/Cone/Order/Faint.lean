module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order.Early

/-! Quantities which vanish with the small window after the limit of the media. The marks near the terminal site which precede another mark are of this kind as soon as every single place is. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order

open MeasureTheory Filter
open Bridge Bridge.Chain
open Height.Wave (Space)
open State (Window)
open scoped ENNReal Topology

variable {ι : Type*} {𝒰 : Filter ι} {M : ι → Medium} {G f h κ κ₀ φ ψ F Ψ : Space → ℝ}
  {α s ρ₀ ρ δ e C₀ : ℝ} {l A B : List (Space → ℝ)} {σ : ∀ i, (M i).I → ℝ≥0∞}

theorem inner_map {K R : Type*} (f : K → R) (l : List K) :
    inner (l.map f) = (inner l).map fun p => (p.1.map f,p.2.map f) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons,inner,ih,List.map_map]; rfl

/-- A quantity of the moving window which vanishes with its scale, after the limit of the media. -/
def Faint (𝒰 : Filter ι) (G : Space → ℝ) (C₀ ρ₀ s : ℝ) (X : (Space → ℝ) → ι → ℝ≥0∞) : Prop :=
  ∀ ε : ℝ≥0∞, ε ≠ 0 → ∃ δ₁ : ℝ, 0 < δ₁ ∧ ∀ δ Ψ, δ ≤ δ₁ → ρ₀ + δ ≤ s → Focus G C₀ Ψ δ →
    Below 𝒰 (X Ψ) fun _ => ε

/-- A bound by the double potential, up to an arbitrary constant, is enough. -/
theorem Faint.of_split (hG : Regular G) (hφ : Window φ ρ) (hh : Window h ρ)
    {X : (Space → ℝ) → ι → ℝ≥0∞} (h' : ∀ ε : ℝ≥0∞, ε ≠ 0 → ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
      ∀ δ Ψ e, ρ₀ + δ ≤ s → Focus G C₀ Ψ δ → 0 ≤ e → Dim G φ h ρ Ψ e →
        Below 𝒰 (X Ψ) fun _ => ε + C * ENNReal.ofReal e) : Faint 𝒰 G C₀ ρ₀ s X := by
  intro ε hε
  have hh' := (ENNReal.half_pos hε).ne'
  obtain ⟨C,hC,hc⟩ := h' _ hh'
  have hC' : C + 1 ≠ ⊤ := by simp [hC]
  have hm : min (ε/2/(C+1)) 1 ≠ 0 := (lt_min (ENNReal.div_pos hh' hC') one_pos).ne'
  have ht : min (ε/2/(C+1)) 1 ≠ ⊤ := (min_lt_of_right_lt ENNReal.one_lt_top).ne
  have hp := ENNReal.toReal_pos hm ht
  obtain ⟨δ₁,hδ₁,hs⟩ := hG.dim hφ hh C₀ hp
  refine ⟨δ₁,hδ₁,fun δ Ψ hδ hδs hΨ => (hc δ Ψ _ hδs hΨ hp.le (hs δ Ψ hδ hΨ)).trans
    (.of_le (.of_forall fun _ => ?_))⟩
  rw [ENNReal.ofReal_toReal ht]
  calc ε/2 + C * min (ε/2/(C+1)) 1 ≤ ε/2 + (C+1) * (ε/2/(C+1)) := by
        gcongr
        · exact le_self_add
        · exact min_le_left _ _
    _ = ε := by rw [ENNReal.mul_div_cancel (by simp) hC',ENNReal.add_halves]

theorem Faint.add {X Y : (Space → ℝ) → ι → ℝ≥0∞} (hX : Faint 𝒰 G C₀ ρ₀ s X)
    (hY : Faint 𝒰 G C₀ ρ₀ s Y) : Faint 𝒰 G C₀ ρ₀ s fun Ψ i => X Ψ i + Y Ψ i := by
  intro ε hε
  have hh := (ENNReal.half_pos hε).ne'
  obtain ⟨δ₁,h₁,hx⟩ := hX _ hh
  obtain ⟨δ₂,h₂,hy⟩ := hY _ hh
  refine ⟨min δ₁ δ₂,lt_min h₁ h₂,fun δ Ψ hδ hδs hΨ => ?_⟩
  simpa only [ENNReal.add_halves] using (hx δ Ψ (hδ.trans (min_le_left _ _)) hδs hΨ).add
    (hy δ Ψ (hδ.trans (min_le_right _ _)) hδs hΨ)

theorem Faint.mono {X Y : (Space → ℝ) → ι → ℝ≥0∞} (hY : Faint 𝒰 G C₀ ρ₀ s Y)
    (h : ∀ δ Ψ, ρ₀ + δ ≤ s → Focus G C₀ Ψ δ → Below 𝒰 (X Ψ) (Y Ψ)) : Faint 𝒰 G C₀ ρ₀ s X := by
  intro ε hε
  obtain ⟨δ₁,h₁,hy⟩ := hY ε hε
  exact ⟨δ₁,h₁,fun δ Ψ hδ hδs hΨ => (h δ Ψ hδs hΨ).trans (hy δ Ψ hδ hδs hΨ)⟩

theorem Faint.zero : Faint 𝒰 G C₀ ρ₀ s fun _ _ => 0 :=
  fun _ _ => ⟨1,one_pos,fun _ _ _ _ _ => .of_le (.of_forall fun _ => zero_le)⟩

/-- The marks near the terminal site which precede another mark vanish with the small window. -/
def Rare (𝒰 : Filter ι) (M : ι → Medium) (G : Space → ℝ) (C₀ : ℝ)
    (σ : ∀ i, (M i).I → ℝ≥0∞) (ρ₀ s : ℝ) (l : List (Space → ℝ)) (h : Space → ℝ) : Prop :=
  Faint 𝒰 G C₀ ρ₀ s fun Ψ i =>
    ((inner (l.map (M i).mark)).map fun p => (M i).pin (σ i) p.1 Ψ p.2 h).sum

/-- It is enough to consider every single place. -/
theorem Rare.of_places (h' : ∀ A B, A ++ B = l → B ≠ [] → Faint 𝒰 G C₀ ρ₀ s fun Ψ i =>
    (M i).pin (σ i) (A.map (M i).mark) Ψ (B.map (M i).mark) h) : Rare 𝒰 M G C₀ σ ρ₀ s l h := by
  have hR : ∀ R : List (List (Space → ℝ) × List (Space → ℝ)),
      (∀ p ∈ R, p.1 ++ p.2 = l ∧ p.2 ≠ []) → Faint 𝒰 G C₀ ρ₀ s fun Ψ i => (R.map fun p =>
        (M i).pin (σ i) (p.1.map (M i).mark) Ψ (p.2.map (M i).mark) h).sum := by
    intro R
    induction R with
    | nil => exact fun _ => Faint.zero
    | cons p R ih =>
      intro hp
      simp only [List.map_cons,List.sum_cons]
      exact (h' p.1 p.2 (hp p List.mem_cons_self).1 (hp p List.mem_cons_self).2).add
        (ih fun q hq => hp q (List.mem_cons_of_mem _ hq))
  have := hR (inner l) (inner_spec l)
  simp only [Rare,inner_map,List.map_map]
  exact this

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order
end
