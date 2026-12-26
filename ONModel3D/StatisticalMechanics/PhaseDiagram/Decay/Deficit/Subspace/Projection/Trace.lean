module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace.Projection
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Local

/-! Counting orthonormal directions by the trace, both at a single site and
across a finite union of complete parity cells. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace.Projection

open Finset

variable {o : Site} {d k : ℕ} {b : ℝ} {E : Site → Site → ℝ} {S U : Finset Site}
  {ι : Type} [Fintype ι] {v : ι → Site → ℝ}

/-- A collection of directions carrying unit mass on `U` is bounded by the trace there. -/
theorem trace_le (h : Low o d k b E) (hE : ∀ x ∈ S, ∑ a, v a x * v a x = E x x)
    (J : Finset ι) (hU : U ⊆ S) (hu : ∀ a ∈ J, ∑ y ∈ U, v a y ^ 2 = 1) :
    (#J:ℝ) ≤ b / (d:ℝ)^3 * #U := by
  calc (#J:ℝ) = ∑ a ∈ J, ∑ y ∈ U, v a y ^ 2 := by
          rw [sum_congr rfl hu]
          simp
    _ = ∑ y ∈ U, ∑ a ∈ J, v a y ^ 2 := sum_comm
    _ ≤ ∑ y ∈ U, b / (d:ℝ)^3 := by
          refine sum_le_sum fun y hy => ?_
          have he := hE y (hU hy)
          simp only [← sq] at he
          exact (sum_le_sum_of_subset_of_nonneg (subset_univ J) fun _ _ _ => sq_nonneg _).trans
            (he.trans_le ((le_abs_self _).trans (h.bound y y)))
    _ = _ := by rw [sum_const, nsmul_eq_mul, mul_comm]

/-- Reindex a family by an initial segment. The same trace estimate supplies
the local overlap and the total count. -/
theorem frame_of_coordinates (h : Low o d k b E)
    (hs : ∀ a, ∃ x ∈ S, ∀ y, v a y ≠ 0 → y ∈ cell o d x)
    (hu : ∀ a, ∑ x ∈ S, v a x ^ 2 = 1)
    (ho : ∀ a a', a ≠ a' → ∑ x ∈ S, v a x * v a' x = 0)
    (he : ∀ x ∈ S, ∀ y ∈ S, ∑ a, v a x * v a y = E x y) :
    ∃ (n : ℕ) (w : Fin n → Site → ℝ), Frame o d b E S n w := by
  classical
  let e := (Fintype.equivFin ι).symm
  let w (i : Fin (Fintype.card ι)) := v (e i)
  have hw (x : Site) (hx : x ∈ S) (y : Site) (hy : y ∈ S) :
      ∑ i, w i x * w i y = E x y :=
    (e.sum_comp fun a => v a x * v a y).trans (he x hx y hy)
  have hdiag (x : Site) (hx : x ∈ S) := hw x hx x hx
  refine ⟨_,w,fun i => hs (e i),fun i => hu (e i),
    fun i j hij => ho (e i) (e j) (fun he => hij (e.injective he)),hw,fun x => ?_,?_⟩
  · let U := S ∩ cell o d x
    let J : Finset (Fin (Fintype.card ι)) := {i | w i x ≠ 0}
    have unit (i) (hi : i ∈ J) : ∑ y ∈ U, w i y ^ 2 = 1 := by
      obtain ⟨z,_,hz⟩ := hs (e i)
      have hi' := (mem_filter.mp hi).2
      have hx : x ∈ cell o d z := hz x hi'
      refine (sum_subset inter_subset_left ?_).trans (hu (e i))
      intro y hy hy'
      have h₁ : w i y = 0 := by
        by_contra h₂
        exact hy' (mem_inter.mpr ⟨hy,mem_cell_trans (mem_cell_symm hx) (hz y h₂)⟩)
      rw [h₁, zero_pow two_ne_zero]
    have hc : (#U:ℝ) ≤ (d:ℝ)^3 := by
      exact_mod_cast (card_le_card (inter_subset_right (s₁ := S) (s₂ := cell o d x))).trans
        (card_cell_le o d x)
    have hd : 0 < (d:ℝ) := by exact_mod_cast h.side
    have hb := h.toLocal.nonneg
    refine (trace_le h hdiag J inter_subset_left unit).trans ?_
    exact (mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ b / (d:ℝ)^3)).trans_eq
      (div_mul_cancel₀ b (by positivity))
  · simpa only [card_univ, Fintype.card_fin] using
      (trace_le h hdiag univ (Subset.refl S) fun i _ => hu (e i))

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace.Projection
end
