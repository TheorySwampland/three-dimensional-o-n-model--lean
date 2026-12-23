module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order.Raise

/-! The recursion for an arbitrary start weight. After at least one mark every further mark multiplies by α and moves the terminal window by one potential. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order

open MeasureTheory Filter
open Bridge Bridge.Chain
open Height.Wave (Space)
open State (Window)
open scoped ENNReal Topology

variable {ι : Type*} {𝒰 : Filter ι} {M : ι → Medium} {G f h κ κ₁ κ₂ φ ψ Ψ : Space → ℝ}
  {α s ρ₀ ρ₁ ρ δ C₀ : ℝ} {l m : List (Space → ℝ)} {σ τ : ∀ i, (M i).I → ℝ≥0∞} {θ : ℝ≥0∞}

/-- The sum of a window and a list of windows. -/
def pile (κ : Space → ℝ) (l : List (Space → ℝ)) : Space → ℝ := l.foldr (fun φ F x => φ x + F x) κ

theorem pile_window (hκ : Window κ ρ) (hl : Windows l ρ) : Window (pile κ l) ρ := by
  induction l with
  | nil => exact hκ
  | cons φ l ih =>
    have h := ih fun ψ hψ => hl ψ (List.mem_cons_of_mem _ hψ)
    have hφ := hl φ List.mem_cons_self
    exact ⟨hφ.continuous.add h.continuous,fun x => add_nonneg (hφ.nonneg x) (h.nonneg x),
      fun x hx => (congrArg₂ (· + ·) (hφ.outside x hx) (h.outside x hx)).trans (add_zero 0)⟩

theorem le_pile (hl : Windows l ρ) (x : Space) : κ x ≤ pile κ l x := by
  induction l with
  | nil => exact le_rfl
  | cons φ l ih =>
    exact (ih fun ψ hψ => hl ψ (List.mem_cons_of_mem _ hψ)).trans
      (le_add_of_nonneg_left ((hl φ List.mem_cons_self).nonneg x))

theorem mem_pile (hκ : Window κ ρ) (hl : Windows l ρ) (hφ : φ ∈ l) (x : Space) : φ x ≤ pile κ l x := by
  induction l with
  | nil => exact absurd hφ List.not_mem_nil
  | cons ψ l ih =>
    have hl' : Windows l ρ := fun ψ hψ => hl ψ (List.mem_cons_of_mem _ hψ)
    rcases List.mem_cons.mp hφ with rfl | h
    · exact le_add_of_nonneg_right ((pile_window hκ hl').nonneg x)
    · exact (ih hl' h).trans (le_add_of_nonneg_left ((hl ψ List.mem_cons_self).nonneg x))

private theorem Start.bounded_list (hσ : Start 𝒰 M ρ σ) (H : Local 𝒰 M G C₀ α ρ₀ ρ)
    (hG : Regular G) (hα : 0 ≤ α) (hκ : Base κ ρ₁) (hh : Window h ρ₀) (h₀ : ρ₀ < s) (h₁ : s < ρ₁)
    (h₂ : ρ₁ < ρ) (R : List (List (Space → ℝ))) (hR : ∀ m ∈ R, Windows m ρ₀) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∃ δ₁ : ℝ, 0 < δ₁ ∧ ∀ δ Ψ, δ ≤ δ₁ → ρ₀ + δ ≤ s → Focus G C₀ Ψ δ →
      Below 𝒰 (fun i => (R.map fun m =>
        (M i).miss (σ i) (m.map (M i).mark) Ψ h (ENNReal.ofReal α)).sum) fun _ => C := by
  induction R with
  | nil => exact ⟨0,ENNReal.zero_ne_top,1,one_pos,fun _ _ _ _ _ => .of_le (.of_forall fun _ => by simp)⟩
  | cons m R ih =>
    obtain ⟨C,hC,δ₁,hδ₁,hc⟩ := ih fun n hn => hR n (List.mem_cons_of_mem _ hn)
    obtain ⟨D,hD,δ₂,hδ₂,hd⟩ := hσ.miss_bounded H hG hα hκ (hR m List.mem_cons_self) hh h₀ h₁ h₂
    refine ⟨D+C,ENNReal.add_ne_top.mpr ⟨hD,hC⟩,min δ₁ δ₂,lt_min hδ₁ hδ₂,fun δ Ψ hδ hδs hΨ => ?_⟩
    simp only [List.map_cons,List.sum_cons]
    exact (hd δ Ψ (hδ.trans (min_le_right _ _)) hδs hΨ).add
      (hc δ Ψ (hδ.trans (min_le_left _ _)) hδs hΨ)

private theorem Start.small_list (hσ : Start 𝒰 M ρ σ) (H : Local 𝒰 M G C₀ α ρ₀ ρ)
    (hG : Regular G) (hα : 0 ≤ α) (hκ : Base κ ρ₁) (hh : Window h ρ₀) (h₀ : ρ₀ < s) (h₁ : s < ρ₁)
    (h₂ : ρ₁ < ρ) (hκ₂ : ∀ x, κ x ≤ κ₂ x) (R : List (List (Space → ℝ)))
    (hR : ∀ m ∈ R, Windows m ρ₀ ∧ (∀ φ ∈ m, ∀ x, φ x ≤ κ₂ x) ∧ 2 ≤ m.length) {ε : ℝ≥0∞}
    (hε : ε ≠ 0) : ∃ δ₁ : ℝ, 0 < δ₁ ∧ ∃ ε₁ : ℝ≥0∞, ε₁ ≠ 0 ∧ ∀ δ Ψ, δ ≤ δ₁ → ρ₀ + δ ≤ s →
      Focus G C₀ Ψ δ →
      (∀ᶠ i in 𝒰, (M i).spread ((M i).spot κ₂) Ψ h (ENNReal.ofReal α) ≤ ε₁) →
      Below 𝒰 (fun i => (R.map fun m =>
        (M i).miss (σ i) (m.map (M i).mark) Ψ h (ENNReal.ofReal α)).sum) fun _ => ε := by
  have k₁ : ρ₀ ≤ ρ := ((h₀.trans h₁).trans h₂).le
  induction R generalizing ε with
  | nil => exact ⟨1,one_pos,1,one_ne_zero,fun _ _ _ _ _ _ => .of_le (.of_forall fun _ => by simp)⟩
  | cons m R ih =>
    have hh' := (ENNReal.half_pos hε).ne'
    obtain ⟨δ₁,hδ₁,ε₁,hε₁,hc⟩ := ih (fun n hn => hR n (List.mem_cons_of_mem _ hn)) hh'
    obtain ⟨hw,hle,hlen⟩ := hR m List.mem_cons_self
    obtain ⟨φ,t,rfl⟩ := List.exists_cons_of_ne_nil (l := m) (by rintro rfl; simp at hlen)
    have ht : t ≠ [] := by rintro rfl; simp at hlen
    have hφ := hw φ List.mem_cons_self
    have ht' : Windows t ρ₀ := fun ψ hψ => hw ψ (List.mem_cons_of_mem _ hψ)
    obtain ⟨δ₂,hδ₂,ε₂,hε₂,hd⟩ := hσ.miss_twice H hG hα hκ hφ ht' ht hh h₀ h₁ h₂ hh'
    obtain ⟨ε₃,hε₃,h₃⟩ := H.miss_control (hκ.mono h₂.le).window (hw.mono k₁) (Window.mono hh k₁)
      hκ₂ hε₂
    obtain ⟨ε₄,hε₄,h₄⟩ := H.miss_control (Window.mono hφ k₁) (ht'.mono k₁) (Window.mono hh k₁)
      (hle φ List.mem_cons_self) hε₂
    have pos {a b : ℝ≥0∞} (ha : a ≠ 0) (hb : b ≠ 0) : min a b ≠ 0 :=
      (lt_min (pos_iff_ne_zero.mpr ha) (pos_iff_ne_zero.mpr hb)).ne'
    refine ⟨min δ₁ δ₂,lt_min hδ₁ hδ₂,min ε₁ (min ε₃ ε₄),pos hε₁ (pos hε₃ hε₄),
      fun δ Ψ hδ hδs hΨ hs => ?_⟩
    simp only [List.map_cons,List.sum_cons]
    have u₁ := hc δ Ψ (hδ.trans (min_le_left _ _)) hδs hΨ
      (hs.mono fun i hi => hi.trans (min_le_left _ _))
    have u₂ := hd δ Ψ (hδ.trans (min_le_right _ _)) hδs hΨ
      (h₃ Ψ (hs.mono fun i hi => hi.trans ((min_le_right _ _).trans (min_le_left _ _))))
      (h₄ Ψ (hs.mono fun i hi => hi.trans ((min_le_right _ _).trans (min_le_right _ _))))
    simpa only [ENNReal.add_halves,List.map_cons] using u₂.add u₁

/-- After at least one mark, one more mark multiplies by α and moves the terminal window by one
potential, for every start weight. -/
theorem Start.forward (hσ : Start 𝒰 M ρ σ) (H : Local 𝒰 M G C₀ α ρ₀ ρ) (hG : Regular G)
    (hα : 0 ≤ α) (hκ : Base κ ρ₁) (hl : Windows l ρ₀) (hne : l ≠ []) (hh : Window h ρ₀)
    (h₀ : ρ₀ < ρ₁) (h₂ : ρ₁ < ρ) :
    Below 𝒰 (fun i => ENNReal.ofReal α * (M i).read (σ i) l h)
        (fun i => (M i).read (σ i) (l ++ [ratio G κ h]) κ) ∧
      Below 𝒰 (fun i => (M i).read (σ i) (l ++ [ratio G κ h]) κ)
        (fun i => ENNReal.ofReal α * (M i).read (σ i) l h) := by
  set s := (ρ₀+ρ₁)/2
  have hs₀ : ρ₀ < s := by simp only [s]; linarith only [h₀]
  have hs₁ : s < ρ₁ := by simp only [s]; linarith only [h₀]
  have k₁ : ρ₀ ≤ ρ := (h₀.trans h₂).le
  have hκ' := hκ.mono h₂.le
  have hlρ := hl.mono k₁
  refine hσ.recursion (C₀ := C₀) H.flat hG hα hκ' hlρ hh hs₀ (hs₁.trans h₂)
    (hσ.rare H hG hα hκ hl hh hs₀ hs₁ h₂) fun δ hδ ε hε => ?_
  obtain ⟨φ,l,rfl⟩ := List.exists_cons_of_ne_nil hne
  have hφ := hl φ List.mem_cons_self
  have hl' : Windows l ρ₀ := fun ψ hψ => hl ψ (List.mem_cons_of_mem _ hψ)
  have hh' := (ENNReal.half_pos hε).ne'
  obtain ⟨C,hC,δ₁,hδ₁,hc⟩ := hσ.bounded_list H hG hα hκ hh hs₀ hs₁ h₂ l.permutations fun m hm =>
    hl'.perm (List.mem_permutations.mp hm)
  have hC' : C + 1 ≠ ⊤ := by simp [hC]
  set θ := min (ε/2) 1 / (C+1)
  have hm : min (ε/2) 1 ≠ 0 := (lt_min (pos_iff_ne_zero.mpr hh') one_pos).ne'
  have hθ : θ ≠ 0 := ENNReal.div_ne_zero.mpr ⟨hm,hC'⟩
  have hθ' : θ ≠ ⊤ := ENNReal.div_ne_top (min_lt_of_right_lt ENNReal.one_lt_top).ne (by simp)
  obtain ⟨δ₂,hδ₂,ε₂,hε₂,hd⟩ := hσ.small_list (κ₂ := pile κ (φ :: l)) H hG hα hκ hh hs₀ hs₁ h₂
    (le_pile hlρ) (φ :: φ :: l).permutations (fun m hm => by
      have hp := List.mem_permutations.mp hm
      have hmem : ∀ ψ ∈ m, ψ ∈ φ :: l := fun ψ hψ => by
        rcases List.mem_cons.mp (hp.mem_iff.mp hψ) with rfl | h
        · exact List.mem_cons_self
        · exact h
      refine ⟨fun ψ hψ => hl ψ (hmem ψ hψ),fun ψ hψ => mem_pile hκ'.window hlρ (hmem ψ hψ),?_⟩
      rw [hp.length_eq]
      simp) (ε := θ*(ε/2)) (mul_ne_zero hθ hh')
  have hδ' : 0 < min δ (min (min δ₁ δ₂) (s-ρ₀)) :=
    lt_min hδ (lt_min (lt_min hδ₁ hδ₂) (sub_pos.mpr hs₀))
  obtain ⟨Ψ,hΨ,hsp⟩ := H.shells (pile κ (φ :: l)) h (pile_window hκ'.window hlρ) hh _ hδ' ε₂ hε₂
  set δ' := min δ (min (min δ₁ δ₂) (s-ρ₀))
  have e₁ : δ' ≤ δ := min_le_left _ _
  have e₂ : δ' ≤ δ₁ := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have e₃ : δ' ≤ δ₂ := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have e₄ : ρ₀ + δ' ≤ s := by
    have : δ' ≤ s-ρ₀ := (min_le_right _ _).trans (min_le_right _ _)
    linarith only [this]
  refine ⟨Ψ,⟨Window.mono hΨ.window e₁,hΨ.unit,hΨ.cap⟩,?_⟩
  refine Below.trans (.of_le (.of_forall fun i => (M i).miss_raise φ l Ψ h _ hθ hθ'))
    ((((hc δ' Ψ e₂ e₄ hΨ).const_mul hθ').add ((hd δ' Ψ e₃ e₄ hΨ hsp).const_mul
      (ENNReal.inv_ne_top.mpr hθ))).trans (.of_le (.of_forall fun _ => ?_)))
  calc θ * C + θ⁻¹ * (θ*(ε/2)) ≤ θ * (C+1) + θ⁻¹ * (θ*(ε/2)) := by gcongr; exact le_self_add
    _ ≤ ε/2 + ε/2 := by
      refine add_le_add ((ENNReal.div_mul_cancel (by simp) hC').le.trans (min_le_left _ _)) ?_
      rw [← mul_assoc,ENNReal.inv_mul_cancel hθ hθ',one_mul]
    _ = ε := ENNReal.add_halves ε

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order
end
