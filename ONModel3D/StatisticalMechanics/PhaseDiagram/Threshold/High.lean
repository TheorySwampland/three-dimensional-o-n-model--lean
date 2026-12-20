module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Threshold.Power
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Threshold.Eliminate
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Threshold.IntegralBound
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Threshold.Gain
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Threshold.Neighborhood

/-! Uniform bounds on the whole torus susceptibility by eliminating the
origin. The strict lower bound for the endpoint only requires nonemptiness
of the set in its definition. See continuity/star.md, (1) and (2). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Threshold

open Filter
open scoped Topology

open MeasureTheory

variable {N : ℕ+} {L : Side} {β : ℝ}

private theorem pair_by_shift {y : Cube L} (hy : y ≠ 0)
    {t : ℝ} (ht : 0 ≤ t) (hp : ∀ k : ℕ, 0 ≤ ∫ η, source L β y η *
      (‖field L β η‖^2-t)^k ∂spinProduct N (Cube L)) :
    pair N β (project L) 0 y ≤ gain N.val t *
      ∑ a : Ray, β * pair N β (project L) (endpoint L a) y := by
  rw [pair_eliminate N L β hy, sum_eliminate N L β hy, ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (torusPartition_pos N β _).le
  have h := integral_le (spinProduct N (Cube L)) N.property ht (source_continuous N L β y)
    (((field_continuous N L β).norm.pow 2).sub (continuous_const (y := t)))
    hp (gain_le N.property ht)
  have hc (x : ℝ) : t + (x - t) = x := (add_comm _ _).trans (sub_add_cancel _ _)
  simp only [Pi.sub_apply,Pi.pow_apply,hc] at h
  exact h

theorem pair_contraction (N : ℕ+) (hb : 0 ≤ β) {y : Cube L} (hy : y ≠ 0) :
    pair N β (project L) 0 y ≤ gain N.val (6*β^2) *
      ∑ a : Ray, β * pair N β (project L) (endpoint L a) y :=
  pair_by_shift hy (by positivity) (power_nonneg N L hb y)

theorem pair_uniform (N : ℕ+) (hb : 0 ≤ β) {y : Cube L} (hy : y ≠ 0) :
    pair N β (project L) 0 y ≤ 1 / (N.val:ℝ) *
      ∑ a : Ray, β * pair N β (project L) (endpoint L a) y := by
  rw [← gain_zero]
  apply pair_by_shift hy le_rfl
  simp only [sub_zero]
  exact unshifted_power_nonneg N L hb y

theorem chi_contraction (hb : 0 ≤ β) (hc : 6*β * gain N.val (6*β^2) < 1) (L : Side) :
    chi N β L ≤ 1 / (1 - 6*β * gain N.val (6*β^2)) :=
  chi_le hb (gain_pos N.property (by positivity)).le hc (fun _ hy => pair_contraction N hb hy)

theorem chi_zero (N : ℕ+) (L : Side) : chi N 0 L ≤ 1 := by
  simpa using chi_contraction (N := N) (β := 0) le_rfl (by simp) L

theorem cutoff_lt_betaStar (h : (unbounded N).Nonempty) : cutoff N.val < betaStar N := by
  obtain ⟨b,hb,hc⟩ := exists_contraction N.property (fun _ ht => gain_strict N.property ht)
  refine hb.trans_le (le_csInf h ?_)
  intro β hβ
  by_contra! hlt
  exact hβ.2 ⟨_,Set.forall_mem_range.mpr (chi_contraction hβ.1.le (hc β hβ.1 hlt.le))⟩

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Threshold
end
