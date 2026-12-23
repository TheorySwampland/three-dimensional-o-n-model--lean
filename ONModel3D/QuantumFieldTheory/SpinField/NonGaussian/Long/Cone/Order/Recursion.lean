module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order.Faint

/-! The recursion for one more mark. If the mean time around the terminal site is α and marks near the terminal site rarely precede another mark, then one more mark multiplies by α and moves the terminal window by one potential. -/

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

/-- One more mark multiplies by α and moves the terminal window by one potential. -/
theorem Start.recursion (hσ : Start 𝒰 M ρ σ) (hM : Flat 𝒰 M G α ρ) (hG : Regular G) (hα : 0 ≤ α)
    (hκ : Base κ ρ) (hl : Windows l ρ) (hh : Window h ρ₀) (h₀ : ρ₀ < s) (h₁ : s < ρ)
    (hr : Rare 𝒰 M G C₀ σ ρ₀ s l h)
    (hm : ∀ δ : ℝ, 0 < δ → ∀ ε : ℝ≥0∞, ε ≠ 0 → ∃ Ψ, Focus G C₀ Ψ δ ∧ Below 𝒰
      (fun i => (M i).miss (σ i) (l.map (M i).mark) Ψ h (ENNReal.ofReal α)) fun _ => ε) :
    Below 𝒰 (fun i => ENNReal.ofReal α * (M i).read (σ i) l h)
        (fun i => (M i).read (σ i) (l ++ [ratio G κ h]) κ) ∧
      Below 𝒰 (fun i => (M i).read (σ i) (l ++ [ratio G κ h]) κ)
        (fun i => ENNReal.ofReal α * (M i).read (σ i) l h) := by
  obtain ⟨C,hC,hc⟩ := hσ.bounded (l ++ [ratio G κ (cut s ρ)]) κ
    (hl.append (.single (hκ.ratio_window hG (cut_window h₁)))) hκ.window
  have hkey (ε : ℝ≥0∞) (hε : ε ≠ 0) (ht : ε ≠ ⊤) : ∃ Ψ,
      Below 𝒰 (fun i => (M i).miss (σ i) (l.map (M i).mark) Ψ h (ENNReal.ofReal α)) (fun _ => ε) ∧
      Below 𝒰 (fun i => ((inner (l.map (M i).mark)).map fun p =>
        (M i).pin (σ i) p.1 Ψ p.2 h).sum) (fun _ => ε) ∧
      Below 𝒰 (fun i => (M i).pin (σ i) (l.map (M i).mark) Ψ [] h) (fun i =>
        (M i).read (σ i) (l ++ [ratio G κ h]) κ + ε * C) ∧
      Below 𝒰 (fun i => (M i).read (σ i) (l ++ [ratio G κ h]) κ) (fun i =>
        (M i).pin (σ i) (l.map (M i).mark) Ψ [] h + ε * C) := by
    have hp := ENNReal.toReal_pos hε ht
    obtain ⟨δ₁,hδ₁,hs₁,ho⟩ := fine_scale hh h₀ (half_pos hp)
    obtain ⟨δ₂,hδ₂,hs₂⟩ := hr ε hε
    obtain ⟨Ψ,hΨ,hmiss⟩ := hm (min δ₁ δ₂) (lt_min hδ₁ hδ₂) ε hε
    have hs : ρ₀ + min δ₁ δ₂ ≤ s := (add_le_add_right (min_le_left _ _) _).trans hs₁
    have hlast := hσ.last hM hG hα hκ hl hh hs h₁ hΨ (half_pos hp)
      (fun x y hxy => ho x y (hxy.trans (min_le_left _ _))) fun i => .refl (M i) l
    have hee : ENNReal.ofReal (2*(ε.toReal/2)) = ε := by
      rw [mul_div_cancel₀ _ (two_ne_zero' ℝ),ENNReal.ofReal_toReal ht]
    rw [hee] at hlast
    have hcut : Below 𝒰 (fun i => ε * (M i).tell (σ i)
        (l.map (M i).mark ++ [(M i).mark (ratio G κ (cut s ρ))]) κ) fun _ => ε * C :=
      .of_le (hc.mono fun i hi => by
        simp only [Medium.read,List.map_append,List.map_cons,List.map_nil] at hi
        exact mul_le_mul_right hi _)
    simp only [Medium.read,List.map_append,List.map_cons,List.map_nil]
    exact ⟨Ψ,hmiss,hs₂ _ Ψ (min_le_right _ _) hs hΨ,
      hlast.1.trans ((Below.refl _).add hcut),hlast.2.trans ((Below.refl _).add hcut)⟩
  constructor
  · refine .absorb (C := 1+C+1) (c := fun _ => 1+C+1) (by simp [hC]) (.of_forall fun _ => le_rfl)
      fun ε hε ht => ?_
    obtain ⟨Ψ,k₁,k₂,k₃,_⟩ := hkey ε hε ht
    refine Below.trans (.of_le (.of_forall fun i => ((M i).balance (σ := σ i)
      (L := l.map (M i).mark) Ψ h (ENNReal.ofReal α)).1)) (((k₂.add k₃).add k₁).trans
        (.of_le (.of_forall fun i => le_of_eq ?_)))
    ring
  · refine .absorb (C := 1+C+1) (c := fun _ => 1+C+1) (by simp [hC]) (.of_forall fun _ => le_rfl)
      fun ε hε ht => ?_
    obtain ⟨Ψ,k₁,_,_,k₄⟩ := hkey ε hε ht
    refine k₄.trans (Below.trans (.add (b := fun i => ENNReal.ofReal α * (M i).read (σ i) l h + ε)
      (Below.trans (.of_le (.of_forall fun i => le_add_self.trans ((M i).balance (σ := σ i)
        (L := l.map (M i).mark) Ψ h (ENNReal.ofReal α)).2)) ((Below.refl _).add k₁)) (Below.refl _))
        (.of_le (.of_forall fun i => ?_)))
    calc _ = ENNReal.ofReal α * (M i).read (σ i) l h + ε * (C+1) := by ring
      _ ≤ _ := by gcongr; exact le_add_self

/-- The recursion for local starts. -/
theorem Local.recursion (H : Local 𝒰 M G C₀ α ρ₀ ρ) (hG : Regular G) (hα : 0 ≤ α) (hκ : Base κ ρ)
    (hκ₀ : Window κ₀ ρ) (hl : Windows l ρ₀) (hh : Window h ρ₀) (hρ : ρ₀ < ρ) :
    Below 𝒰 (fun i => ENNReal.ofReal α * (M i).read ((M i).spot κ₀) l h)
        (fun i => (M i).read ((M i).spot κ₀) (l ++ [ratio G κ h]) κ) ∧
      Below 𝒰 (fun i => (M i).read ((M i).spot κ₀) (l ++ [ratio G κ h]) κ)
        (fun i => ENNReal.ofReal α * (M i).read ((M i).spot κ₀) l h) := by
  have hσ := H.start κ₀ hκ₀
  have hs₀ : ρ₀ < (ρ₀+ρ)/2 := by linarith only [hρ]
  have hs₁ : (ρ₀+ρ)/2 < ρ := by linarith only [hρ]
  have hhρ := Window.mono hh hρ.le
  have hlρ : Windows l ρ := fun φ hφ => Window.mono (hl φ hφ) hρ.le
  refine hσ.recursion (C₀ := C₀) H.flat hG hα hκ hlρ hh hs₀ hs₁ (.of_places fun A B hAB hB => ?_)
    fun δ hδ ε hε => ?_
  · obtain ⟨B,φ,rfl⟩ := List.eq_nil_or_concat B |>.resolve_left hB
    rw [List.concat_eq_append] at hAB ⊢
    have hA' : Windows A ρ := fun ψ hψ => hlρ ψ (hAB ▸ List.mem_append_left _ hψ)
    have hB' : Windows B ρ := fun ψ hψ => hlρ ψ (hAB ▸ List.mem_append_right _
      (List.mem_append_left _ hψ))
    have hφ : Window φ ρ₀ := hl φ (hAB ▸ List.mem_append_right _
      (List.mem_append_right _ (List.mem_singleton_self φ)))
    obtain ⟨C,hC,hc⟩ := H.early hG hα hκ hκ₀ hA' hB' hφ hh hρ hs₁
    exact .of_split hG (Window.mono hφ hρ.le) hhρ fun ε _ => ⟨C,hC,fun δ Ψ e hδ hΨ he hD =>
      Below.trans (hσ.pin_cells hA' (hB'.append (.single (Window.mono hφ hρ.le)))
      hh hδ hs₁ hΨ fun T χ hT => hc T χ δ Ψ e hT hΨ.window he hD)
        (.of_le (.of_forall fun _ => le_add_self))⟩
  · obtain ⟨D,hD,hd⟩ := hσ.total (hlρ.append hlρ) hhρ
    set ε' := min (ε/(D+1)) 1
    have hε' : ε' ≠ 0 := (lt_min (ENNReal.div_pos hε (by simp [hD])) one_pos).ne'
    obtain ⟨Ψ,hΨ,hsp⟩ := H.shells κ₀ h hκ₀ hh δ hδ (ε'*ε') (mul_ne_zero hε' hε')
    refine ⟨Ψ,hΨ,.of_le ?_⟩
    filter_upwards [miss_small (σ := fun i => (M i).spot κ₀) (L := fun i => l.map (M i).mark) hε'
      (min_lt_of_right_lt ENNReal.one_lt_top).ne hsp (hd.mono fun i hi => by
        rwa [← List.map_append])] with i hi
    refine hi.trans ((mul_le_mul_left (min_le_left _ _) _).trans ?_)
    exact (ENNReal.div_mul_cancel (by simp) (by simp [hD])).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order
end
