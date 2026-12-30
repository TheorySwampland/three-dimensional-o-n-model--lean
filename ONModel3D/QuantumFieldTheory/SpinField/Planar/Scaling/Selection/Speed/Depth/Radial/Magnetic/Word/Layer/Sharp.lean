module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Layer.Assemble

/-! Transfer the refinement and weighted decay estimates for scalar
words to the coefficient norms of the retained table. -/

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

/-- After a degree-dependent starting depth, refinement is exponential
and a fixed margin remains in the graph weight. -/
def Sharp (l : Filter σ) (Λ : Ω → ℝ) (A : σ → ℝ) (N : σ → ℕ)
    (p : σ → ℕ → Ω → FormalMultilinearSeries ℝ X ℝ) : Prop :=
  ∀ i, ∃ C ≥ (1:ℝ), ∃ c > (0:ℝ), ∃ K ≥ (0:ℝ), ∃ δ > (0:ℝ),
    (∀ᶠ s in l, ∀ t, Λ t ≤ A s → ∀ j ∈ Ico (start C (Λ t)) (N s),
      ‖p s j t i - p s (j+1) t i‖ ≤ K * exp (-c * j)) ∧
    ∀ ε > (0:ℝ), ∃ K₀ ≥ (0:ℝ), ∀ᶠ s in l, ∀ t, Λ t ≤ A s →
      ∀ j ∈ Icc (start C (Λ t)) (N s),
        ‖p s j t i‖ ≤ K₀ * exp (ε * j - δ * Λ t)

theorem later {u a b : ℝ} (hu : 0 ≤ u) (h : a ≤ b) : start a u ≤ start b u :=
  Nat.ceil_mono (mul_le_mul_of_nonneg_right h (add_nonneg zero_le_one hu))

theorem Matches.bounds (h : Matches l S A N p v C) (hp : Sharp l S.size A N p) (i : ℕ) :
    LayerBounds l (S.degree X i) A N (fun s j => v s j i) := by
  obtain ⟨D,hD,c,hc,K,hK,δ,hδ,hstep,hgrowth⟩ := hp i
  have hd t := later (S.nonneg t) (le_max_left C D)
  have hc' t := later (S.nonneg t) (le_max_right C D)
  refine ⟨max C D,hD.trans (le_max_right _ _),c,hc,K,hK,δ,hδ,?_,?_⟩
  · filter_upwards [h i,hstep] with s hs hb t ht j hj
    obtain ⟨h₁,h₂⟩ := mem_Ico.mp hj
    have h₃ := (hd t).trans h₁
    rw [map_sub,hs t ht j (mem_Icc.mpr ⟨h₃,h₂.le⟩),
      hs t ht (j+1) (mem_Icc.mpr ⟨h₃.trans j.le_succ,h₂⟩)]
    exact hb t ht j (mem_Ico.mpr ⟨(hc' t).trans h₁,h₂⟩)
  intro ε hε
  obtain ⟨K₀,h₀,hg⟩ := hgrowth ε hε
  refine ⟨K₀,h₀,?_⟩
  filter_upwards [h i,hg] with s hs hb t ht j hj
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp hj
  rw [hs t ht j (mem_Icc.mpr ⟨(hd t).trans h₁,h₂⟩)]
  exact hb t ht j (mem_Icc.mpr ⟨(hc' t).trans h₁,h₂⟩)

theorem Matches.last (h : Matches l S A N p v C) (hC : 1 ≤ C) {a : σ → ℝ}
    (hr : Room l a A N) :
    ∀ᶠ s in l, ∀ t, S.size t ≤ A s →
      S.read t (Selection.Path.origin (v s (N s))) = Selection.Path.origin (p s (N s) t) := by
  filter_upwards [h 0,hr.depths C hC] with s hs hN t ht
  exact congrArg (fun L : Coeff X ℝ 0 => L (fun _ => 0))
    (hs t ht (N s) (mem_Icc.mpr ⟨(start_mono hC ht).trans hN,le_rfl⟩))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Layer
end
