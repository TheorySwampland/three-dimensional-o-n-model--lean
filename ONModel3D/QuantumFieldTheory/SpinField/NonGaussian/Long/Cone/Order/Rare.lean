module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order.Scarce

/-! Early marks vanish for every start weight. The first mark of the chain is either a given window or a member of the fine partition, and both are transferred to local starts. -/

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

/-- The chain starts with the mark near the terminal site. -/
private theorem Start.rare_first (hσ : Start 𝒰 M ρ σ) (H : Local 𝒰 M G C₀ α ρ₀ ρ) (hG : Regular G)
    (hα : 0 ≤ α) (hκ : Base κ ρ₁) (hB : Windows B ρ₀) (hφ : Window φ ρ₀) (hh : Window h ρ₀)
    (h₀ : ρ₀ < s) (h₁ : s < ρ₁) (h₂ : ρ₁ < ρ) : Faint 𝒰 G C₀ ρ₀ s fun Ψ i =>
      (M i).pin (σ i) [] Ψ ((B ++ [φ]).map (M i).mark) h := by
  have k₀ : ρ₀ ≤ ρ₁ := (h₀.trans h₁).le
  have k₁ : ρ₀ ≤ ρ := k₀.trans h₂.le
  have hκ' := hκ.mono h₂.le
  have hcut := cut_window h₁
  refine .of_split hG (Window.mono hφ k₀) (Window.mono hh k₀) fun ε hε => ?_
  obtain ⟨K,hK,hdark⟩ := hσ.dark_cells (ψ := cut s ρ₁) (B := B) H.flat hG hα hκ' h₂
    (Window.mono hφ k₁) hh k₁ (Window.mono hcut h₂.le) (hB.mono k₁) (C₀ := C₀) hε
  obtain ⟨C,hC,hlight⟩ := hσ.light_bound (s := ρ₁) H.flat hG hκ' h₂.le
  obtain ⟨C₁,hC₁,hc₁⟩ := (H.mono h₂.le).early (A := []) hG hα hκ hκ.window .nil (hB.mono k₀) hφ hh
    (h₀.trans h₁) h₁
  obtain ⟨C₂,hC₂,hc₂⟩ := (H.mono h₂.le).early_start hG hα hκ (hB.mono k₀) hφ hh (h₀.trans h₁) h₁
  refine ⟨C*K*(C₁+C₂),ENNReal.mul_ne_top (ENNReal.mul_ne_top hC hK) (by simp [hC₁,hC₂]),
    fun δ Ψ e hδ hΨ he hD => ?_⟩
  refine (hσ.mono h₂.le).pin_cells (A := []) .nil ((hB.mono k₀).append (.single (Window.mono hφ k₀)))
    hh hδ h₁ hΨ fun T χ hT => ?_
  have hhp (p : Space) : Window (fun b => h b * Ψ (p-b)) ρ :=
    Window.mul (Window.mono hh k₁) (hΨ.window.continuous.comp (continuous_const.sub continuous_id))
      fun _ => hΨ.window.nonneg _
  have hl' : Windows (B ++ [φ]) ρ := (hB.mono k₁).append (.single (Window.mono hφ k₁))
  have hd := hdark K le_rfl hK T (fun p => χ p :: B)
    (fun p i => (M i).dark (σ i) κ ρ₁ K (χ p) :: B.map (M i).mark) δ Ψ hΨ
    (fun p hp => Windows.append (l := [χ p]) (.single (Window.mono (hT.window p hp) h₂.le))
      (hB.mono k₁)) (fun p i => .cons ((M i).dark_le _) (Medium.Under.refl _ _)) fun i => by
        have hs := load_sum (M i).graph (σ := σ i) (τ := (M i).raw κ) (q := (M i).q) []
          ((B ++ [φ]).map (M i).mark) T fun p => (M i).dark (σ i) κ ρ₁ K (χ p)
        rw [hT.dark_sum] at hs
        simp only [List.nil_append,List.map_append,List.map_cons,List.map_nil] at hs
        simp only [Medium.tell,List.cons_append,List.map_append,List.map_cons,List.map_nil]
        exact hs.le
  have hp (p) (hp : p ∈ T) := hlight (χ p) (B ++ [φ]) (fun b => h b * Ψ (p-b)) (hT.window p hp) hl'
    (hhp p) K
  refine Below.trans (.of_le (.of_forall fun i => ?_)) ((hd.add ((Below.sum T hp).trans
    (Below.trans (.of_le (.of_forall fun i => ?_)) (((hc₁ T χ δ Ψ e hT hΨ.window he hD).add
      (hc₂ T χ δ Ψ e hT hΨ.window he hD)).const_mul (ENNReal.mul_ne_top hC hK))))).trans
        (.of_le (.of_forall fun i => le_of_eq (by ring))))
  · rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun p _ => ?_
    simp only [List.nil_append,Medium.read,List.map_cons]
    refine ((M i).tell_split (σ := σ i) (κ := κ) (s := ρ₁) (K := K) (χ p) _ _).le.trans ?_
    rw [add_comm]
    simp only [List.map_append,List.map_cons,List.map_nil,List.cons_append,le_refl]
  · rw [← Finset.mul_sum,Finset.sum_add_distrib]
    exact le_rfl

/-- The chain starts with a given mark. -/
private theorem Start.rare_next (hσ : Start 𝒰 M ρ σ) (H : Local 𝒰 M G C₀ α ρ₀ ρ) (hG : Regular G)
    (hα : 0 ≤ α) (hκ : Base κ ρ₁) (hψ : Window ψ ρ₀) (hA : Windows A ρ₀) (hB : Windows B ρ₀)
    (hφ : Window φ ρ₀) (hh : Window h ρ₀) (h₀ : ρ₀ < s) (h₁ : s < ρ₁) (h₂ : ρ₁ < ρ) :
    Faint 𝒰 G C₀ ρ₀ s fun Ψ i =>
      (M i).pin (σ i) ((ψ :: A).map (M i).mark) Ψ ((B ++ [φ]).map (M i).mark) h := by
  have k₀ : ρ₀ ≤ ρ₁ := (h₀.trans h₁).le
  have k₁ : ρ₀ ≤ ρ := k₀.trans h₂.le
  have hκ' := hκ.mono h₂.le
  have hcut := cut_window h₁
  have hcat {R : ℝ} {φ : Space → ℝ} {L : List (Space → ℝ)} (h : Window φ R) (hL : Windows L R) :
      Windows (φ :: L) R := Windows.append (l := [φ]) (.single h) hL
  refine .of_split hG (Window.mono hφ k₀) (Window.mono hh k₀) fun ε hε => ?_
  obtain ⟨K,hK,hdark⟩ := hσ.dark_cells (ψ := ψ) (B := A ++ cut s ρ₁ :: B) H.flat hG hα hκ' h₂
    (Window.mono hφ k₁) hh k₁ (Window.mono hψ k₁)
    ((hA.mono k₁).append (hcat (Window.mono hcut h₂.le) (hB.mono k₁))) (C₀ := C₀) hε
  obtain ⟨C,hC,hlight⟩ := hσ.light_bound (s := ρ₁) H.flat hG hκ' h₂.le
  obtain ⟨C₁,hC₁,hc₁⟩ := (H.mono h₂.le).early (A := ψ :: A) hG hα hκ hκ.window
    (hcat (Window.mono hψ k₀) (hA.mono k₀)) (hB.mono k₀) hφ hh (h₀.trans h₁) h₁
  obtain ⟨C₂,hC₂,hc₂⟩ := (H.mono h₂.le).early (A := A) hG hα hκ (Window.mono hψ k₀)
    (hA.mono k₀) (hB.mono k₀) hφ hh (h₀.trans h₁) h₁
  refine ⟨C*K*(C₁+C₂),ENNReal.mul_ne_top (ENNReal.mul_ne_top hC hK) (by simp [hC₁,hC₂]),
    fun δ Ψ e hδ hΨ he hD => ?_⟩
  refine (hσ.mono h₂.le).pin_cells (hcat (Window.mono hψ k₀) (hA.mono k₀))
    ((hB.mono k₀).append (.single (Window.mono hφ k₀))) hh hδ h₁ hΨ fun T χ hT => ?_
  have hhp (p : Space) : Window (fun b => h b * Ψ (p-b)) ρ :=
    Window.mul (Window.mono hh k₁) (hΨ.window.continuous.comp (continuous_const.sub continuous_id))
      fun _ => hΨ.window.nonneg _
  have hl' (p) (hp : p ∈ T) : Windows (A ++ χ p :: (B ++ [φ])) ρ := (hA.mono k₁).append
    (hcat (Window.mono (hT.window p hp) h₂.le) ((hB.mono k₁).append (.single (Window.mono hφ k₁))))
  have hd := hdark K le_rfl hK T (fun p => ψ :: (A ++ χ p :: B))
    (fun p i => (M i).dark (σ i) κ ρ₁ K ψ :: (A ++ χ p :: B).map (M i).mark) δ Ψ hΨ
    (fun p hp => hcat (Window.mono hψ k₁) ((hA.mono k₁).append
      (hcat (Window.mono (hT.window p hp) h₂.le) (hB.mono k₁))))
    (fun p i => .cons ((M i).dark_le _) (Medium.Under.refl _ _)) fun i => by
        have hs := load_sum (M i).graph (σ := σ i) (τ := (M i).raw κ) (q := (M i).q)
          ((M i).dark (σ i) κ ρ₁ K ψ :: A.map (M i).mark) ((B ++ [φ]).map (M i).mark) T
          fun p => (M i).mark (χ p)
        rw [hT.mark_sum] at hs
        simp only [List.cons_append,List.map_append,List.map_cons,List.map_nil] at hs
        simp only [Medium.tell,List.cons_append,List.map_append,List.map_cons,List.map_nil,
          List.append_assoc]
        exact hs.le
  have hp (p) (hp : p ∈ T) := hlight ψ (A ++ χ p :: (B ++ [φ])) (fun b => h b * Ψ (p-b))
    (Window.mono hψ k₀) (hl' p hp) (hhp p) K
  refine Below.trans (.of_le (.of_forall fun i => ?_)) ((hd.add ((Below.sum T hp).trans
    (Below.trans (.of_le (.of_forall fun i => ?_)) (((hc₁ T χ δ Ψ e hT hΨ.window he hD).add
      (hc₂ T χ δ Ψ e hT hΨ.window he hD)).const_mul (ENNReal.mul_ne_top hC hK))))).trans
        (.of_le (.of_forall fun i => le_of_eq (by ring))))
  · rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun p _ => ?_
    simp only [List.cons_append,Medium.read,List.map_cons]
    refine ((M i).tell_split (σ := σ i) (κ := κ) (s := ρ₁) (K := K) ψ _ _).le.trans ?_
    rw [add_comm]
    simp only [List.map_append,List.map_cons,List.map_nil,List.cons_append,List.append_assoc,le_refl]
  · rw [← Finset.mul_sum,Finset.sum_add_distrib]
    exact le_rfl

/-- Marks near the terminal site which precede another mark vanish for every start weight. -/
theorem Start.rare (hσ : Start 𝒰 M ρ σ) (H : Local 𝒰 M G C₀ α ρ₀ ρ) (hG : Regular G)
    (hα : 0 ≤ α) (hκ : Base κ ρ₁) (hl : Windows l ρ₀) (hh : Window h ρ₀)
    (h₀ : ρ₀ < s) (h₁ : s < ρ₁) (h₂ : ρ₁ < ρ) : Rare 𝒰 M G C₀ σ ρ₀ s l h := by
  refine .of_places fun A B hAB hB => ?_
  obtain ⟨B,φ,rfl⟩ := List.eq_nil_or_concat B |>.resolve_left hB
  rw [List.concat_eq_append] at hAB ⊢
  have hB' : Windows B ρ₀ := fun ψ hψ => hl ψ (hAB ▸ List.mem_append_right _
    (List.mem_append_left _ hψ))
  have hφ : Window φ ρ₀ := hl φ (hAB ▸ List.mem_append_right _
    (List.mem_append_right _ (List.mem_singleton_self φ)))
  cases A with
  | nil => exact hσ.rare_first H hG hα hκ hB' hφ hh h₀ h₁ h₂
  | cons ψ A =>
    exact hσ.rare_next H hG hα hκ (hl ψ (hAB ▸ List.mem_append_left _ List.mem_cons_self))
      (fun φ hφ => hl φ (hAB ▸ List.mem_append_left _ (List.mem_cons_of_mem _ hφ))) hB' hφ hh h₀ h₁ h₂

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order
end
