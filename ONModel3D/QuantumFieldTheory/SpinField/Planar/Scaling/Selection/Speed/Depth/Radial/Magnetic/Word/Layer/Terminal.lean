module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Layer.Sharp
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Terminal

/-! The true zero coefficient may be substituted on the active
labels alone. Its weighted decay follows from the finite-depth estimates
and the comparison at the last depth. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Layer

open Filter Network Meet.Weight
open scoped Topology
open Finset Real

variable {σ Ω X : Type*} [MeasurableSpace Ω] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {l : Filter σ} {Λ : Ω → ℝ} {A : σ → ℝ} {N : σ → ℕ}
    {S : Space Ω (Table.Map Ω) ℝ} {C H : ℝ}
    {p : σ → ℕ → Ω → FormalMultilinearSeries ℝ X ℝ}
    {v : σ → ℕ → FormalMultilinearSeries ℝ X (Table.Map Ω)}
    {z : σ → Table.Map Ω} {a : σ → ℝ}

theorem active_level (hz : ∀ᶠ s in l, ∀ t, A s < S.size t → S.read t (z s) = 0)
    (ht : TerminalError l S z A N v)
    (h : ∀ i, LayerBounds l (S.degree X i) A N (fun s j => v s j i)) (i : ℕ) :
    Level l (S.degree X i) A N (fun s => raw S z A N v s i) (fun s j => v s j i) := by
  by_cases hi : i = 0
  · subst i
    obtain ⟨ct,hct,Kt,hKt,ht'⟩ := ht
    obtain ⟨D,hD,c,hc,K,hK,δ,hδ,hstep,hgrowth⟩ := h 0
    refine ⟨D,hD,min c ct,lt_min hc hct,max K Kt,hK.trans (le_max_left _ _),δ,hδ,?_,hgrowth⟩
    filter_upwards [hstep,hz,ht'] with s hs hs₀ hs'
    constructor
    · intro t hu
      rw [Magnetic.read_zero_norm]
      change ‖S.read t (Selection.Path.origin (raw S z A N v s))‖ ≤ _
      rw [origin_raw,hs₀ t hu,norm_zero]
      exact mul_nonneg (hK.trans (le_max_left _ _)) (exp_pos _).le
    · intro t hu
      rw [Magnetic.read_zero_norm]
      change ‖S.read t (Selection.Path.origin (v s (N s)) -
        Selection.Path.origin (raw S z A N v s))‖ ≤ _
      rw [origin_raw]
      exact Magnetic.weaken (hs' t hu) hKt (le_max_right _ _) (min_le_right _ _) (Nat.cast_nonneg _)
    intro t hu j hj
    exact Magnetic.weaken (hs t hu j hj) hK (le_max_left _ _) (min_le_left _ _) (Nat.cast_nonneg _)
  exact Magnetic.level_pos hi (h i)

theorem Matches.data (h : Matches l S A N p v C) (hC : 1 ≤ C) (hH : 0 ≤ H)
    (hr : Room l a A N) (hp : Sharp l S.size A N p) (hb : Crude l S.size A N p C H)
    (hz : ∀ᶠ s in l, ∀ t, A s < S.size t → S.read t (z s) = 0)
    (ht : TerminalError l S z A N v) :
    Data l S A N (raw S z A N v) z v := by
  have he := active_level hz ht (h.bounds hp)
  refine ⟨?_,he,C,hC,H,hH,h.rough hb⟩
  obtain ⟨c,hc,K,hK,h'⟩ := (he 0).decay hr
  refine ⟨c,hc,K,hK,?_⟩
  filter_upwards [h'] with s hs t
  have hf := hs t
  rw [Magnetic.read_zero_norm] at hf
  change ‖S.read t (Selection.Path.origin (raw S z A N v s))‖ ≤ _ at hf
  rw [origin_raw] at hf
  exact hf

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Layer
end
