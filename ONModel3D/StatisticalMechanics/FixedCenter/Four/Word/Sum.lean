module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Word.Scale

/-! Summing over the roots of the transported insertions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Word


open PhaseDiagram MeasureTheory Four.Stream
open scoped ENNReal

variable {N : ℕ+} {V E J : Type} {s L : ℝ} {G : Graph N V E}
  {p : Profile N V E} {X : Finset V} {Y : Finset E} {i : V} {k m : ℕ}
  {q : XY.Charge (Table V E)} {ξ : J → XY.Charge (Table V E)} {b : J → ℝ}
variable [Fintype V] [Fintype E] [Fintype J] [DecidableEq V] [DecidableEq E]

omit [Fintype E] in
theorem Patch.sum_root {f : V → ℝ} (P : Patch G ξ k m) (hf : ∀ i, 0 ≤ f i) :
    (∑ j, f (P.root j)) ≤ (m + 1 : ℝ) * ∑ i, f i := by
  calc
    _ = ∑ j : J, ∑ i : V, if P.root j = i then f i else 0 := by simp
    _ ≤ _ := by
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right
        ((Nat.cast_le.mpr (P.root_card i)).trans (le_add_of_nonneg_right zero_le_one)) (hf i)

omit [Fintype E] in
theorem Family.card (h : Family G ξ k m) :
    (Fintype.card J : ℝ) ≤ (m + 1 : ℝ) * Fintype.card V := by
  obtain ⟨P⟩ := h
  simpa using P.sum_root (f := fun _ => 1) (fun _ => zero_le_one)

theorem Family.sum {v : ℝ} (h : Family G ξ k m) (hs : 0 < s) (hs' : s ≤ 1)
    (hv : Scale G.β m v) :
    v * (∑ j, ∫ x, inserted G s ξ (fun _ => v) (ξ j) x ∂G.snap s) ≤
      shift N G.β k m v *
        (∑ i, ∫ x, Harmonic.endpoint G.a G.b G.c G.d k (x.1.1 i) *
          tilt G s ξ (fun _ => v) x ∂G.snap s) +
      (v ^ 4 * Fintype.card J) * ∫ x, tilt G s ξ (fun _ => v) x ∂G.snap s := by
  obtain ⟨P⟩ := h
  have h₁ := Finset.sum_le_sum (s := Finset.univ) fun j _ => P.site hs hs' hv j
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul] at h₁
  have h₂ := P.sum_root (fun i => anchor_nonneg G ξ (fun _ => v) hs (fun _ => hv.pos.le) i k)
  have h₃ := mul_le_mul_of_nonneg_left h₂ (overhead_pos N G.β k m hv.large).le
  refine (mul_le_mul_of_nonneg_left (h₁.trans (add_le_add_left h₃ _)) hv.pos.le).trans_eq ?_
  unfold shift
  ring

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Word
end
