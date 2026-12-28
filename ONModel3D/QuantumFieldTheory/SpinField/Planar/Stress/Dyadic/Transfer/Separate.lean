module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Profile

/-! Two predetermined shell widths separate long pairs and triples.
We fix a reference report before the height refresh. A possible
third report decides which of the two widths to use. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Nets

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

/-- The only two shell scales used, independently of the number of
reports in the whole patch. -/
def shellScale (δ : ℝ) : Prop := δ = 1 / 512 ∨ δ = 1 / 65536

private theorem three_indices {n : ℕ} (hn : n ≤ 3) {i j k : Fin n}
    (hi : i ≠ j) (hj : j ≠ k) (hk : i ≠ k) (t : Fin n) (ht : t ≠ j) :
    t = i ∨ t = k := by omega

theorem separate_distances {n : ℕ} (hn : n ≤ 3) {w : ℝ} (hw : 0 < w)
    (z : Fin n → ℝ) {i j : Fin n} (hi : z i = 0) (hj : w / 4 < z j) :
    ∃ δ : ℝ, shellScale δ ∧ ∃ l : Fin n,
      (z l ≤ δ * w ∧ ∀ t, t ≠ l → 48 * δ * w ≤ z t) ∨
      (48 * δ * w ≤ z l ∧ ∀ t, t ≠ l → z t ≤ δ * w) := by
  by_cases h : ∀ t, t ≠ i → w / 1024 ≤ z t
  · exact ⟨1 / 65536, Or.inr rfl, i, Or.inl ⟨by linarith,
      fun t ht => le_trans (by linarith) (h t ht)⟩⟩
  push Not at h
  obtain ⟨k, hk, hk'⟩ := h
  have hij : i ≠ j := by rintro rfl; linarith
  have hjk : j ≠ k := by rintro rfl; linarith
  refine ⟨1 / 512, Or.inl rfl, j, Or.inr ⟨by linarith, ?_⟩⟩
  intro t ht
  rcases three_indices hn hij hjk (Ne.symm hk) t ht with rfl | rfl <;> linarith

variable (N : Nets) {δ : ℝ} {ω : Sample} {i j : Label} {r : ℕ}

open scoped Classical in
def band (r : ℕ) (ω : Sample) (i : Label) (δ : ℝ) (inner : Bool) : Finset Site :=
  (box r).filter fun x => if inner then x ∈ N.region ω i (3 * δ)
    else x ∉ N.region ω i (40 * δ)

theorem length_bound (hM : ∀ b, 65536 ≤ N.depth b) (hδ : shellScale δ) (b : Bool) :
    N.length b ≤ δ * N.width := by
  have h := hM b
  rw [depth, le_div_iff₀ (N.length_pos b)] at h
  rcases hδ with rfl | rfl <;> linarith [N.length_pos b]

theorem band_inner (hM : ∀ b, 65536 ≤ N.depth b) (hδ : shellScale δ)
    (h : ‖N.point ω j - N.point ω i‖ ≤ δ * N.width) :
    N.footprint r ω j ⊆ N.band r ω i δ true := by
  intro x hx
  obtain ⟨hb, h₁⟩ := N.mem_footprint.mp hx
  simp [band, N.mem_region]
  refine ⟨hb, ?_⟩
  have h₂ := norm_sub_le_norm_sub_add_norm_sub (Grid.embed x) (N.point ω j)
    (embed (N.anchor ω i))
  have h₃ := norm_sub_le_norm_sub_add_norm_sub (N.point ω j) (N.point ω i)
    (embed (N.anchor ω i))
  linarith [N.length_bound hM hδ j.1, N.point_anchor ω i, N.length_four j.1]

theorem band_outer (hM : ∀ b, 65536 ≤ N.depth b) (hδ : shellScale δ)
    (h : 48 * δ * N.width ≤ ‖N.point ω j - N.point ω i‖) :
    N.footprint r ω j ⊆ N.band r ω i δ false := by
  intro x hx
  obtain ⟨hb, h₁⟩ := N.mem_footprint.mp hx
  simp [band, N.mem_region]
  refine ⟨hb, ?_⟩
  rw [norm_sub_rev] at h₁
  have ha := N.point_anchor ω i
  rw [norm_sub_rev] at ha
  have h₂ := norm_sub_le_norm_sub_add_norm_sub (N.point ω j) (Grid.embed x) (N.point ω i)
  have h₃ := norm_sub_le_norm_sub_add_norm_sub (Grid.embed x) (embed (N.anchor ω i))
    (N.point ω i)
  linarith [N.length_bound hM hδ j.1, N.length_four j.1]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Nets
end
