module

public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Compare.Result

/-! The inserted charge has strictly positive mean on the lattice. This
follows from the Ward identity and the nonzero coupling to its pendant. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Factor

open LeeYang MeasureTheory PhaseDiagram Moderate Moderate.Compare

variable {N : ℕ+} {a b : Fin N} {β s h : ℝ}

private theorem diagonal_pos {I : Type} [Fintype I] {H : (I → Spin N) → ℝ}
    (hc : Continuous H) (i : I) (b : Fin N) :
    0 < mean H (fun σ => (σ i).val b * (σ i).val b) := by
  have hp := measurePreserving_eval (fun _ : I => sphereLaw N) i
  have he := integral_map (μ := Measure.pi fun _ : I => sphereLaw N) hp.measurable.aemeasurable
    (f := fun t : Spin N => t.val b ^ 2) (by fun_prop)
  rw [hp.map_eq, integral_coordinate_sq] at he
  have hn : 0 < ∫ σ, (σ i).val b ^ 2 ∂prior I N := (show (0:ℝ) < 1 / (N:ℕ) by positivity).trans_eq he
  obtain ⟨B,hB⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  have hf : Continuous fun σ : I → Spin N => (σ i).val b ^ 2 := (continuous_coord i b).pow 2
  simp only [← sq]
  refine div_pos ((mul_pos (Real.exp_pos (-B)) hn).trans_le ?_) (LeeYang.partition_pos hc)
  rw [← integral_const_mul]
  refine integral_mono ((hf.const_mul _).integrable_of_hasCompactSupport (.of_compactSpace _))
    ((hf.mul hc.rexp).integrable_of_hasCompactSupport (.of_compactSpace _)) fun σ => ?_
  have hh : -B ≤ H σ := neg_le.mp ((neg_le_abs _).trans (hB σ (Set.mem_univ _)))
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hh) (sq_nonneg _)

theorem magnetization_pos (hab : a ≠ b) (hβ : 0 ≤ β) (hs : 0 ≤ s) (hs' : s ≤ 1)
    (hh : 0 < h) (hh' : h ≤ 1) (k : ℕ) (x : DyadicTorus k) :
    0 < mean (dyadicAction β a b k s h) (fun σ => (σ (.inl x)).val a) := by
  let H := dyadicAction β a b k s h
  let K (y : DyadicTorus k) := mean H fun σ => (σ (.inl x)).val b * (σ (.inr y)).val b
  have hp := diagonal_pos (continuous_dyadic β a b k s h) (.inl x) b
  have hu : 0 < K x := (mul_pos (floor_pos N) hp).trans_le
    (lattice_empty_le hab hβ hs (dyadicProjection k) (dyadic_step_ne_zero k) hs' hh.le hh' x x)
  have he : 0 < ∑ y, K y := Finset.sum_pos'
    (fun y _ => pendant_empty_nonneg hab hβ hs hh.le _ (.inl x) (.inr y))
    ⟨x,Finset.mem_univ _,hu⟩
  exact (mul_pos hh he).trans_eq (pendant_ward hab hβ hs hh.le (dyadicProjection k) (.inl x))

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Factor
end
