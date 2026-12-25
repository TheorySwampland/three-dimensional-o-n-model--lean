module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Polynomial
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Gram

/-! Nested polynomial ranges and the diagonal estimate in deficit-mirror.md, L1.5. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit

open Finset

variable {o : Site} {d k : ℕ} {b : ℝ} {P Q : Site → Site → ℝ}

theorem PolynomialOn.mono {S T : Finset Site} {f : Site → ℝ} (h : PolynomialOn k S f) (ht : T ⊆ S) :
    PolynomialOn k T f := by
  obtain ⟨E, a, he, hf⟩ := h
  exact ⟨E, a, he, fun y hy => hf y (ht hy)⟩

theorem Low.reproduce (h : Low o d k b P) {x : Site} {f : Site → ℝ}
    (hf : PolynomialOn k (cell o d x) f) : ∑ z ∈ cell o d x, P x z * f z = f x := by
  have h₁ := h.complement.kill_poly hf
  simp only [sub_mul, sum_sub_distrib, ite_mul, one_mul, zero_mul, sum_ite_eq,
    ite_eq_left (mem_cell_self o h.side x)] at h₁
  exact (sub_eq_zero.1 h₁).symm

theorem Low.sq_sum (h : Low o d k b P) (x : Site) :
    ∑ z ∈ cell o d x, P z x ^ 2 = P x x := by
  simp only [sq]
  exact congrFun (congrFun h.gram x) x

/-- For a polynomial coarse range the diagonal of the difference is bounded by the
diagonal of the fine projection. The loss is exactly the volume ratio. -/
theorem Low.band_eight (h : Low o d k b P) (h' : Low o (d*2) k b Q)
    (hQ : ∀ x y, PolynomialOn k (cell o (d*2) x) fun z => Q z y) :
    High o (d*2) k (8 * b) fun x y => P x y - Q x y := by
  let D := fun x y => P x y - Q x y
  let C := cell o (d*2)
  have hsub := cell_subset_mul o d (show 1 ≤ 2 by decide)
  have hh := h.band h'
  have he (x y : Site) : rowGram o (d*2) D x y = D x y := by
    have h₁ : ∑ z ∈ C x, P z x * P z y = P x y :=
      (h.toLocal.rowGram_eq (hsub x) y).symm.trans (congrFun (congrFun h.gram x) y)
    have h₂ : ∑ z ∈ C x, P z x * Q z y = Q x y := by
      rw [sum_congr rfl fun z _ => congrArg (· * Q z y) (h.symmetric z x),
        ← h.toLocal.sum_cell (hsub x)]
      exact h.reproduce ((hQ x y).mono (hsub x))
    have h₃ : ∑ z ∈ C x, Q z x * P z y = Q x y := by
      by_cases hy : y ∈ C x
      · rw [show C x = C y from (cell_eq_of_mem hy).symm]
        rw [sum_congr rfl fun z _ => by
          show Q z x * P z y = P y z * Q z x
          rw [h.symmetric y z, mul_comm], ← h.toLocal.sum_cell (hsub y)]
        exact (h.reproduce ((hQ y x).mono (hsub y))).trans (h'.symmetric y x)
      · rw [h'.toLocal.zero hy]
        exact sum_eq_zero fun z hz => by
          rw [h.toLocal.zero (show y ∉ cell o d z from fun hy' =>
            hy (mem_cell_trans hz (hsub z hy'))), mul_zero]
    have h₄ : ∑ z ∈ C x, Q z x * Q z y = Q x y := congrFun (congrFun h'.gram x) y
    change ∑ z ∈ C x, (P z x - Q z x) * (P z y - Q z y) = P x y - Q x y
    simp only [sub_mul, mul_sub, sum_sub_distrib, h₁, h₂, h₃, h₄, sub_self, sub_zero]
  have hdiag (x : Site) : ∑ z ∈ C x, D z x ^ 2 ≤ b / (d:ℝ)^3 := by
    simp only [sq]
    refine (he x x).trans_le ((sub_le_self _ ?_).trans ((le_abs_self _).trans (h.bound x x)))
    rw [← h'.sq_sum]
    exact sum_nonneg fun _ _ => sq_nonneg _
  refine ⟨⟨h'.side, hh.support, 0, .inl rfl, fun x y => ?_⟩, hh.kill⟩
  simp only [ite_self, sub_zero]
  have hd : (0:ℝ) < d := by exact_mod_cast h.side
  have hb := h.toLocal.nonneg
  rw [show 8 * b / ((↑(d * 2)) : ℝ)^3 = b / (d:ℝ)^3 by push_cast; field_simp; ring]
  by_cases hy : y ∈ C x
  · have hy' : ∑ z ∈ C x, D z y ^ 2 ≤ b / (d:ℝ)^3 := by
      rw [show C x = C y from (cell_eq_of_mem hy).symm]
      exact hdiag y
    change |D x y| ≤ _
    rw [← he x y, rowGram]
    refine (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp ?_
    rw [sq_abs, sq (b / _)]
    exact (sum_mul_sq_le_sq_mul_sq (C x) (fun z => D z x) (fun z => D z y)).trans
      (mul_le_mul (hdiag x) hy' (sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
  · rw [hh.toLocal.zero hy, abs_zero]
    positivity

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit
end
