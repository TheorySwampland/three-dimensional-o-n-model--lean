module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order.Miss
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order.Last

/-! Local starts. The mean time in small windows around the terminal site is α in mean square, so one more mark costs at most the factor α. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order

open MeasureTheory Filter
open Bridge Bridge.Chain
open Height.Wave (Space)
open State (Window)
open scoped ENNReal Topology

/-- In windows around the terminal site which are arbitrarily small and have total potential one, the
time of the local bridge is α in mean square. -/
def Shells {ι : Type*} (𝒰 : Filter ι) (M : ι → Medium) (G : Space → ℝ)
    (C₀ α ρ₀ ρ : ℝ) : Prop :=
  ∀ κ h, Window κ ρ → Window h ρ₀ → ∀ δ : ℝ, 0 < δ → ∀ ε : ℝ≥0∞, ε ≠ 0 →
    ∃ Ψ, Focus G C₀ Ψ δ ∧
      ∀ᶠ i in 𝒰, (M i).spread ((M i).spot κ) Ψ h (ENNReal.ofReal α) ≤ ε

/-- The complete local input. -/
structure Local {ι : Type*} (𝒰 : Filter ι) (M : ι → Medium) (G : Space → ℝ) (C₀ α ρ₀ ρ : ℝ) :
    Prop where
  flat : Flat 𝒰 M G α ρ
  start : ∀ κ, Window κ ρ → Start 𝒰 M ρ fun i => (M i).spot κ
  shells : Shells 𝒰 M G C₀ α ρ₀ ρ

variable {ι : Type*} {𝒰 : Filter ι} {M : ι → Medium} {G f h κ κ₀ φ Ψ : Space → ℝ}
  {α s ρ₀ ρ δ e C₀ : ℝ} {l : List (Space → ℝ)} {σ : ∀ i, (M i).I → ℝ≥0∞}

/-- A scale on which the window h varies by at most e and which fits between two radii. -/
theorem fine_scale (hh : Window h ρ₀) (hρ : ρ₀ < ρ) (he : 0 < e) :
    ∃ δ : ℝ, 0 < δ ∧ ρ₀ + δ ≤ ρ ∧ ∀ x y, ‖x-y‖ ≤ δ → |h x - h y| ≤ e := by
  obtain ⟨d,hd,ho⟩ := Window.uniform hh he
  refine ⟨min (d/2) (ρ-ρ₀),lt_min (half_pos hd) (sub_pos.mpr hρ),?_,fun x y hxy => ho x y ?_⟩
  · linarith only [min_le_right (d/2) (ρ-ρ₀)]
  · linarith only [hxy,min_le_left (d/2) (ρ-ρ₀),hd]

/-- The mean square controls the distance along every marked chain. -/
theorem miss_small {C : ℝ≥0∞} {L : ∀ i, List ((M i).I → ℝ≥0∞)} {ε : ℝ≥0∞} (hε : ε ≠ 0)
    (ht : ε ≠ ⊤) (hs : ∀ᶠ i in 𝒰, (M i).spread (σ i) Ψ h (ENNReal.ofReal α) ≤ ε*ε)
    (hC : ∀ᶠ i in 𝒰, final (M i).graph (σ i) [] ((M i).raw h) (tally (L i ++ L i) (M i).q)
      (M i).q ≤ C) :
    ∀ᶠ i in 𝒰, (M i).miss (σ i) (L i) Ψ h (ENNReal.ofReal α) ≤ ε * (C+1) := by
  filter_upwards [hs,hC] with i h₁ h₂
  refine ((M i).miss_split Ψ h _ hε ht).trans ?_
  rw [mul_add,mul_one]
  refine add_le_add (mul_le_mul_right h₂ _) ((mul_le_mul_right h₁ _).trans_eq ?_)
  rw [← mul_assoc,ENNReal.inv_mul_cancel hε ht,one_mul]

/-- One more mark before the common window costs at most the factor α. -/
theorem Local.upper (H : Local 𝒰 M G C₀ α ρ₀ ρ) (hG : Regular G) (hα : 0 ≤ α) (hκ : Base κ ρ)
    (hκ₀ : Window κ₀ ρ) (hl : Windows l ρ) (hh : Window h ρ₀) (hρ : ρ₀ < ρ) :
    Below 𝒰 (fun i => (M i).read ((M i).spot κ₀) (l ++ [ratio G κ h]) κ)
      (fun i => ENNReal.ofReal α * (M i).read ((M i).spot κ₀) l h) := by
  have hσ := H.start κ₀ hκ₀
  have hs₀ : ρ₀ < (ρ₀+ρ)/2 := by linarith only [hρ]
  have hs₁ : (ρ₀+ρ)/2 < ρ := by linarith only [hρ]
  have hhρ := Window.mono hh hρ.le
  obtain ⟨C,hC,hc⟩ := hσ.bounded (l ++ [ratio G κ (cut ((ρ₀+ρ)/2) ρ)]) κ
    (hl.append (.single (hκ.ratio_window hG (cut_window hs₁)))) hκ.window
  obtain ⟨D,hD,hd⟩ := hσ.total (hl.append hl) hhρ
  refine .absorb (C := C + (D+1)) (by simp [hC,hD])
    (c := fun i => (M i).read ((M i).spot κ₀) (l ++ [ratio G κ (cut ((ρ₀+ρ)/2) ρ)]) κ + (D+1))
    (hc.mono fun i hi => add_le_add_left hi _) fun ε hε ht => ?_
  have he : 0 < ε.toReal/2 := half_pos (ENNReal.toReal_pos hε ht)
  obtain ⟨δ,hδ,hδs,ho⟩ := fine_scale hh hs₀ he
  obtain ⟨Ψ,hΨ,hsp⟩ := H.shells κ₀ h hκ₀ hh δ hδ (ε*ε) (mul_ne_zero hε hε)
  have hlast := (hσ.last H.flat hG hα hκ hl hh hδs hs₁ hΨ he ho fun i => .refl (M i) l).2
  have hee : ENNReal.ofReal (2*(ε.toReal/2)) = ε := by
    rw [mul_div_cancel₀ _ (two_ne_zero' ℝ),ENNReal.ofReal_toReal ht]
  have hmiss := miss_small (σ := fun i => (M i).spot κ₀) (L := fun i => l.map (M i).mark)
    hε ht hsp (hd.mono fun i hi => by rwa [← List.map_append])
  rw [hee] at hlast
  simp only [Medium.read,List.map_append,List.map_cons,List.map_nil]
  refine hlast.trans (.of_le ?_)
  filter_upwards [hmiss] with i hi
  have hb := ((M i).balance (σ := (M i).spot κ₀) (L := l.map (M i).mark) Ψ h (ENNReal.ofReal α)).2
  refine (add_le_add_left ((le_add_self.trans hb).trans (add_le_add_right hi _)) _).trans_eq ?_
  simp only [Medium.tell]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order
end
