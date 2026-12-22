module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Wave.Clearance

/-! A uniform estimate for every admissible prefix. The clearance
parameter can be zero. At a long segment the ordering of the original
list supplies the entire prescribed gap J. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Wave

open Budget

variable {δ η : ℝ} {k₀ k J N n j : ℕ} {X : ℕ → ℝ} {s : Segment}
    {L M : List Segment}

theorem height_last (ω : ℕ → Coeff) (δ : ℝ) (k₀ k : ℕ) (L : List Segment)
    (s : Segment) :
    height ω δ k₀ k (L ++ [s]) = height ω δ k₀ k L ∘
      block ω (amplitude δ k₀ k s) s.v (layers k s) := by
  funext x
  rw [height_append]
  rfl

theorem variation (hL : Admissible X η k₀ k J N L) (hk₀ : 0 < k₀) (hk : 0 < k)
    (hδ : 0 ≤ δ) (hsm : 12*(δ + 1/(k₀:ℝ)^2) ≤ 1/10)
    (hn : ∀ s ∈ L, n ≤ s.u)
    (hj : ∀ s ∈ L, s.long = false → n+j ≤ s.u) (ω : ℕ → Coeff) :
    Variation (height ω δ k₀ k L) n (variationCost δ (1/(k₀:ℝ)^2) j) := by
  have he : (0:ℝ) ≤ 1/(k₀:ℝ)^2 := by positivity
  induction L using List.reverseRecOn generalizing n j with
  | nil => exact Variation.initial n (cost_nonneg hδ he j)
  | append_singleton L s ih =>
    have hm := hL.sublist (List.sublist_append_left L [s])
    have ho (t) (ht : t ∈ L) := ((List.pairwise_append.mp hL.ordered).2.2 t ht s List.mem_cons_self).1
    have hs := hL.valid s (by simp)
    have hu := hn s (by simp)
    rw [height_last,amplitude,layers]
    cases hl : s.long with
    | false =>
      have hgap := hj s (by simp) hl
      have hv := hs.lt hk₀ hk
      have h := ih hm ho (j := 0) (fun t ht _ => ho t ht)
      obtain ⟨v,hv'⟩ := Nat.exists_eq_succ_of_ne_zero (show s.v ≠ 0 by omega)
      rw [hv'] at h ⊢
      exact ((h.short hδ he (by linarith only [hsm,hδ]) ω).skip
        (by omega : n ≤ v) hδ he).mono (cost_anti δ he (by omega))
    | true =>
      have hv : s.u + k = s.v := by
        unfold Segment.Valid at hs
        rw [ite_eq_left hl] at hs
        exact hs.1
      have h := ih hm ho (j := n+j-s.v) (by
        intro t ht ht'
        have := hj t (List.mem_append_left _ ht) ht'
        have := ho t ht
        omega)
      have ht : δ / (k:ℝ) ≤ δ := div_le_self hδ (by exact_mod_cast hk)
      have hw := h.waves (by omega : k ≤ s.v) hδ he (by positivity : 0 ≤ δ / (k:ℝ))
        ht (by linarith only [hsm,ht,he]) ω
      exact (hw.skip (by omega : n ≤ s.v-k) hδ he).mono (cost_anti δ he (by omega))

theorem before (hL : Admissible X η k₀ k J N (L ++ s::M))
    (hk₀ : 0 < k₀) (hk : 0 < k) (hδ : 0 ≤ δ) (hsm : 12*(δ+1/(k₀:ℝ)^2) ≤ 1/10)
    (ω : ℕ → Coeff) :
    Variation (height ω δ k₀ k L) s.v (variationCost δ (1/(k₀:ℝ)^2) (if s.long then J else 0)) := by
  have ho (t) (ht : t ∈ L) := (List.pairwise_append.mp hL.ordered).2.2 t ht s List.mem_cons_self
  refine variation (hL.sublist (List.sublist_append_left _ _)) hk₀ hk hδ hsm
    (fun t ht => (ho t ht).1) ?_ ω
  intro t ht h
  split
  · exact (ho t ht).2 h ‹s.long = true›
  · exact (ho t ht).1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Wave
end
