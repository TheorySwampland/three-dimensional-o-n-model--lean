module

public import ONModel3D.StatisticalMechanics.LayerBridge.Surface.Rare

/-! For a law invariant under one coordinate step, each visit in the
perpendicular section gives a column of visits in the cube.
See os/vector/surface.md, line 88. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Surface

open Filter LayerChain Prism

variable {N : ℕ+} {β : ℝ}

theorem rare_perpendicular {S : Set (State N β)} (hs : Rare S) (k : Fin 3)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ L : ℕ in atTop, ∀ μ : State N β, translate (Pi.single k 1) μ.val = μ.val →
      ((visits L μ S ∩ face k L).card : ℝ) ≤ ε * (L:ℝ) := by
  filter_upwards [hs ε he, eventually_gt_atTop 0] with L h hL μ hμ
  have ht (j : ℕ) : translate (Pi.single k (j:ℤ)) μ.val = μ.val := by
    induction j with
    | zero => rw [Nat.cast_zero, Pi.single_zero, translate_zero]
    | succ j ih => rw [Nat.cast_succ, Pi.single_add, ← translate_add, ih, hμ]
  let A := visits L μ S ∩ face k L
  have ha : ∀ x ∈ A, x k = 0 := fun x hx => face_flat k L x (Finset.mem_inter.mp hx).2
  have hc : column k A 0 (L-1) ⊆ visits L μ S := by
    intro x hx
    obtain ⟨hl, hu, hy⟩ := (mem_column_iff ha).mp hx
    obtain ⟨hv, hf⟩ := Finset.mem_inter.mp hy
    refine mem_visits.mpr ⟨?_, ?_⟩
    · rw [← column_face k L]
      exact (mem_column_iff (face_flat k L)).mpr ⟨by omega, by omega, hf⟩
    · have hm : moved x μ = moved (x - Pi.single k (x k)) μ := by
        apply Subtype.ext
        change translate x μ.val = translate (x - Pi.single k (x k)) μ.val
        have hi := ht (x k).toNat
        rw [Int.toNat_of_nonneg hl] at hi
        exact (show translate x μ.val =
          translate (x - Pi.single k (x k)) (translate (Pi.single k (x k)) μ.val) by
            rw [translate_add, add_sub_cancel]).trans (by rw [hi])
      rw [hm]
      exact (mem_visits.mp hv).2
  have hh := Finset.card_le_card hc
  rw [column_card ha, Nat.sub_add_cancel hL] at hh
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hL : 0 < (L:ℝ))
  rw [← Nat.cast_mul, mul_left_comm, ← sq]
  exact (Nat.cast_le.mpr hh).trans (h μ)

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Surface
