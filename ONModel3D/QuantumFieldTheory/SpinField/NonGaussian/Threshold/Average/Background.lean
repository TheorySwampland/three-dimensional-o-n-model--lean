module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Average.Window
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Log
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Kernel.Bound.Result

/-! The last averaging step of embedding/association/peak.md (6).
After choosing a pair with small mean deficit, the positive Wick
pairing at the outer scale survives in the background kernel. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Average

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram

variable {β : ℝ} [IsBoundaryPhase β] {ν : ProbabilityMeasure (SpinConfiguration 2)}

theorem deficit_shift (hν : IsFreeBoundaryState β ν) (o z x y : Site) :
    Bridge.deficit ν o (o+z) (o+x) (o+y) = Bridge.deficit ν 0 z x y := by
  have hp (i : Site) : Continuous fun σ : SpinConfiguration 2 => XY.point (σ i) :=
    XY.point.continuous.comp (continuous_apply i)
  have h := integral_translate o ν (XY.continuous_re.comp
    (((hp 0).mul (hp z)).div' ((hp x).mul (hp y))))
  rw [(translationInvariant_iff _).mp (state_of_free hν).stationary o] at h
  have he : Bridge.fourPoint ν o (o+z) (o+x) (o+y) = Bridge.fourPoint ν 0 z x y := by
    simpa only [Bridge.fourPoint,Function.comp_apply,Pi.div_apply,Pi.mul_apply,shift,add_zero]
      using h.symm
  simp only [Bridge.deficit,add_sub_cancel_left,add_sub_add_left_eq_sub,sub_zero,he]

/-- Sum over the inner window before spending half of the guaranteed
pairing on the deficit. No individual smallness at each site is needed. -/
theorem background_sum_lower (hν : IsFreeBoundaryState β ν) {v : ℕ} (hv : 0 < v)
    {a d : ℝ} (ha : 0 < a) (hd : 0 < d) (hg : a * boxDensity ν v ≤ axial ν v)
    {S : Finset Site} {x y : Site} (hy : d * axial ν v ≤ twoPoint ν y)
    (hx : ∀ z ∈ S, d * axial ν v ≤ twoPoint ν (x-z))
    (hsmall : (∑ z ∈ S, Bridge.deficit ν 0 z x y) ≤
      ((d*a)^2/2) * S.card * (boxDensity ν v)^2) :
    (d/2) * S.card * axial ν v ≤ ∑ z ∈ S, Bridge.background ν y z x := by
  have hY := twoPoint_pos hν y
  have hA := boxDensity_pos hν hv
  have hG := axial_pos hν v
  have hloss : (∑ z ∈ S, Bridge.deficit ν 0 z x y) / twoPoint ν y ≤
      (d/2) * S.card * axial ν v := by
    rw [div_le_iff₀ hY]
    refine hsmall.trans ?_
    calc
      _ = (S.card : ℝ) / 2 * (d * (a * boxDensity ν v))^2 := by ring
      _ ≤ (S.card : ℝ) / 2 * (d * axial ν v)^2 := by gcongr
      _ ≤ (S.card : ℝ) / 2 * (d * axial ν v * twoPoint ν y) := by rw [sq]; gcongr
      _ = _ := by ring
  have hpoint (z : Site) (hz : z ∈ S) : d * axial ν v ≤
      Bridge.background ν y z x + Bridge.deficit ν 0 z x y / twoPoint ν y := by
    have he : Bridge.background ν y z x = twoPoint ν (x-z) +
        twoPoint ν x * twoPoint ν (y-z) / twoPoint ν y -
        Bridge.deficit ν 0 z x y / twoPoint ν y := by
      rw [free_unique hν free_boundary]
      exact Bridge.background_eq_sub_deficit beta_pos y z x
    rw [he,sub_add_cancel]
    exact (hx z hz).trans (le_add_of_nonneg_right (div_nonneg
      (mul_nonneg (twoPoint_nonneg hν _) (twoPoint_nonneg hν _)) hY.le))
  have hsum := Finset.sum_le_sum hpoint
  rw [Finset.sum_const,nsmul_eq_mul,Finset.sum_add_distrib,← Finset.sum_div] at hsum
  linarith only [hsum,hloss]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Average
