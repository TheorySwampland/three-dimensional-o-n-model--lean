module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Comparison
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge.Kernel.Cube
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge.Kernel.Position

/-! Lower bound for a remote denominator in xy-threshold/separation.md.
The cut at radius r+1 puts both ends outside the box of radius r. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Separation

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold
open Critical.Cut

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {r : ℕ}

private theorem outside {e : LatticeBond} (he : e ∈ crossing (box (r+1))) :
    e.1 ∉ box r ∧ target e ∉ box r := by
  rcases mem_crossing.mp he with ⟨_,h⟩ | ⟨h,_⟩
  · exact ⟨fun hx => h (Pressure.step_mem_box_succ hx e.2).1,
      fun hy => h (Pressure.box_succ _ hy)⟩
  · refine ⟨fun hx => h (Pressure.box_succ _ hx),fun hy => h ?_⟩
    simpa [target] using (Pressure.step_mem_box_succ hy e.2).2

private theorem surface (r : ℕ) :
    ((crossing (box (r+1))).card : ℝ) ≤ 384 * ((r:ℝ)+1)^2 := by
  have hi : crossing (box (r+1)) ⊆
      (box (r+1+1) \ box r) ×ˢ (Finset.univ : Finset (Fin 3)) :=
    fun e he => Finset.mem_product.mpr
      ⟨Finset.mem_sdiff.mpr ⟨(crossing_ends he).1,(outside he).1⟩, Finset.mem_univ _⟩
  refine (Nat.cast_le.mpr (Finset.card_le_card hi)).trans ?_
  have hs := box_subset (show r ≤ r+1+1 by omega)
  rw [Finset.card_product,Finset.card_sdiff_of_subset hs,Finset.card_univ,Fintype.card_fin,
    Nat.cast_mul,Nat.cast_sub (Finset.card_le_card hs),Pressure.box_card,Pressure.box_card]
  push_cast
  linarith only [sq_nonneg (r:ℝ),Nat.cast_nonneg (α := ℝ) r]

theorem axial_cut (hν : IsFreeBoundaryState betaChi ν) :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℕ, 1 ≤ C * ((r:ℝ)+1)^2 * axial ν r := by
  have hs := state_of_free hν
  have hb := hs.pos
  have hbnd : Bound betaChi ν := by
    obtain ⟨ht,hg,_⟩ := isotropicState_spec 2 betaChi
    exact hs.unique _ ht hg ▸ PhaseDiagram.Threshold.isotropic_bound
      (N := 2) (by decide) hb
  let A := 2 * betaChi * Real.exp 2 / ((2:ℕ+) : ℝ)
  have hA : 0 < A := by unfold A; positivity
  refine ⟨A * 768,by positivity,fun r => ?_⟩
  have hl : 1 ≤ ratio betaChi ν (r+1) :=
    le_of_not_gt fun h => hs.divergent (hbnd.summable hb.le h)
  have ha := axial_nonneg hν r
  calc
    1 ≤ A * mass ν (r+1) := hl
    _ ≤ A * (384 * ((r:ℝ)+1)^2 * (2 * axial ν r)) := mul_le_mul_of_nonneg_left ?_ hA.le
    _ = _ := by ring
  unfold mass
  refine (Finset.sum_le_card_nsmul _ _ (2 * axial ν r) ?_).trans ?_
  · intro e he
    obtain ⟨hx,hy⟩ := outside he
    rw [edgeSum,sub_zero,sub_zero,two_mul]
    exact add_le_add (twoPoint_le_axial_of_notMem hν hx) (twoPoint_le_axial_of_notMem hν hy)
  · rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (surface r) (by positivity)

theorem box_cut (hν : IsFreeBoundaryState betaChi ν) :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℕ, ∀ x ∈ box r,
      1 ≤ C * ((r:ℝ)+1)^2 * twoPoint ν x := by
  obtain ⟨C,hC,h⟩ := axial_cut hν
  refine ⟨C*9,by positivity,fun r x hx => (h (3*r)).trans ?_⟩
  exact mul_le_mul (by push_cast; nlinarith [mul_nonneg hC.le (Nat.cast_nonneg (α := ℝ) r)])
    (Charge.twoPoint_axis_le hν (Charge.Cube.l1_le hx)) (axial_nonneg hν _) (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Separation
