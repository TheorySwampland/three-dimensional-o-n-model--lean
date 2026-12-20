module

public import ONModel3D.StatisticalMechanics.CenterPlane.Triangle

/-! Backwards propagation along the diagonal of center-plane/diamond.md,
lines 71–81. The first vertex is fixed on the plane. All later vertices
can be assigned the same spin transverse to the first. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.CenterPlane

variable {N : ℕ+} {k l : Fin 3} {a : Site} {r : ℕ}

/-- The adjacent sums propagate membership in the last line. At radius
one the two endpoint conditions already concern the same vector. -/
theorem backward_zero {δ : ℕ → SpinSpace N} {v e : SpinSpace N} (hr : 1 ≤ r)
    (he : e ∉ ℝ ∙ v) (h0 : δ 0 ∈ ℝ ∙ v) (hlast : δ (r - 1) ∈ ℝ ∙ e)
    (hsum : ∀ i, 0 < i → i < r → δ (i - 1) + δ i ∈ ℝ ∙ e) : δ 0 = 0 := by
  have hmem (n : ℕ) (hn : n ≤ r - 1) : δ n ∈ ℝ ∙ e := by
    induction hn using Nat.decreasingInduction with
    | self => exact hlast
    | of_succ m hm ih =>
      have hs := hsum (m + 1) (Nat.succ_pos _) (by omega)
      simpa only [Nat.add_sub_cancel, add_sub_cancel_right] using (ℝ ∙ e).sub_mem hs ih
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hmem 0 (Nat.zero_le _))
  by_cases hz : c = 0
  · rw [← hc, hz, zero_smul]
  · apply (he _).elim
    rw [← hc] at h0
    simpa only [inv_smul_smul₀ hz] using (ℝ ∙ v).smul_mem c⁻¹ h0

theorem exists_transverse (hN : 2 ≤ N.val) (v : Spin N) : ∃ e : Spin N, e.val ∉ ℝ ∙ v.val := by
  have : Fact (Module.finrank ℝ (SpinSpace N) = (N.val - 1) + 1) :=
    ⟨by rw [finrank_euclideanSpace_fin]; omega⟩
  have hv : v.val ≠ 0 := norm_ne_zero_iff.mp (by simp)
  let B := OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) (N.val - 1) hv
  let i : Fin (N.val - 1) := ⟨0, by omega⟩
  have hi : ‖(B i).val‖ = 1 := B.norm_eq_one i
  refine ⟨⟨(B i).val, mem_sphere_zero_iff_norm.mpr hi⟩, ?_⟩
  intro he
  have hz : (B i).val = 0 :=
    inner_self_eq_zero.mp (Submodule.inner_right_of_mem_orthogonal he (B i).property)
  exact one_ne_zero (hi.symm.trans (congrArg norm hz |>.trans norm_zero))

theorem exists_completion (hN : 2 ≤ N.val) (hkl : k ≠ l) (hak : a k = 0)
    (_hal : a l = 0) (_hr : 1 ≤ r) (τ : SpinConfiguration N) :
    ∃ σ : SpinConfiguration N, Set.EqOn σ τ (plane k) ∧
      ∃ e : Spin N, e.val ∉ ℝ ∙ (σ (vertex k l a r 0)).val ∧
        ∀ i, 0 < i → i ≤ r → σ (vertex k l a r i) = e := by
  obtain ⟨e, he⟩ := exists_transverse hN (τ (vertex k l a r 0))
  let σ : SpinConfiguration N := fun x => if x k = 0 then τ x else e
  have heq : Set.EqOn σ τ (plane k) := fun _ hx => ite_eq_left hx
  refine ⟨σ, heq, e, ?_, ?_⟩
  · rw [heq (show vertex k l a r 0 ∈ plane k from vertex_k hkl hak r 0)]
    exact he
  · intro i hi _
    exact ite_eq_right (by rw [vertex_k hkl hak]; omega)

theorem exists_completion_zero (hN : 2 ≤ N.val) (hkl : k ≠ l) (hak : a k = 0)
    (hal : a l = 0) (hr : 1 ≤ r) (τ : SpinConfiguration N)
    (δ : SpinConfiguration N → ℕ → SpinSpace N)
    (h0 : ∀ σ, δ σ 0 ∈ ℝ ∙ (σ (vertex k l a r 0)).val)
    (hlast : ∀ σ, δ σ (r - 1) ∈ ℝ ∙ (σ (vertex k l a r r)).val)
    (hsum : ∀ σ i, 0 < i → i < r →
      δ σ (i - 1) + δ σ i ∈ ℝ ∙ (σ (vertex k l a r i)).val) :
    ∃ σ : SpinConfiguration N, Set.EqOn σ τ (plane k) ∧ δ σ 0 = 0 := by
  obtain ⟨σ, heq, e, he, hv⟩ := exists_completion hN hkl hak hal hr τ
  refine ⟨σ, heq, backward_zero hr he (h0 σ) ?_ ?_⟩
  · rw [← hv r hr le_rfl]
    exact hlast σ
  · intro i hi hir
    rw [← hv i hi hir.le]
    exact hsum σ i hi hir

end QFTModel.ONModel3D.StatisticalMechanics.CenterPlane
end
