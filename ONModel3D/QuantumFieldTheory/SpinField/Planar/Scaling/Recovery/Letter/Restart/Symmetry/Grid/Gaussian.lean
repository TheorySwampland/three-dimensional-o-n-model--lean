module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Restart.Symmetry.Grid.Base
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Reflection through the half-step center takes closed cells to
closed cells. The two boundary points of each test have zero volume,
so the same symmetry is exact for the half-open Gaussian readout. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Restart.Symmetry.Grid

open MeasureTheory UniqueCFT.Geometry.Sector.Level.Mesh

open ProbabilityTheory Quantize.Plan

variable {m : ℕ}

private theorem reflect_cell {x : ℝ} {i : Index m} (hx : x ∈ cell i) :
    (m:ℝ)⁻¹ - x ∈ cell (reverse m i) := by
  have h₁ : left (reverse m i) = (m:ℝ)⁻¹ - right i := by
    simp only [left,right,reverse,Int.cast_neg]
    ring
  have h₂ : right (reverse m i) = (m:ℝ)⁻¹ - left i := by
    simp only [left,right,reverse,Int.cast_neg]
    ring
  constructor
  · rcases hx.2 with h|h
    · exact .inl (congrArg Neg.neg h)
    exact .inr (h₁.trans_le (sub_le_sub_left h _))
  rcases hx.1 with h|h
  · left
    change -i.val = hi m
    rw [h,lo,hi,neg_neg]
  exact .inr ((sub_le_sub_left h _).trans_eq h₂.symm)

private theorem reflect_index (hm : 0 < m) (i : Index m) :
    ∀ᵐ z : ℝ, Quantize.Grid.index m ((m:ℝ)⁻¹-z) = reverse m i ↔
      Quantize.Grid.index m z = i := by
  have hn (x : ℝ) : ∀ᵐ z : ℝ, z ≠ x := by
    rw [ae_iff]
    simp
  filter_upwards [hn (left i),hn (right i),hn ((m:ℝ)⁻¹ - left (reverse m i)),
    hn ((m:ℝ)⁻¹ - right (reverse m i))] with z hl hr hu hv
  have test {x : ℝ} {j : Index m} (hx : x ∈ cell j) (h₁ : x ≠ left j) (h₂ : x ≠ right j) :
      Quantize.Grid.index m x = j := by
    apply (unique hm _ (Quantize.Grid.mem_cell hm x)).symm
    exact ⟨hx.1.imp_right fun h => h.lt_of_ne h₁.symm,hx.2.imp_right fun h => h.lt_of_ne h₂⟩
  constructor
  · intro h
    have he := Quantize.Grid.mem_cell hm ((m:ℝ)⁻¹-z)
    rw [h] at he
    have hr' := reflect_cell he
    rw [involutive m i,sub_sub_cancel] at hr'
    exact test hr' hl hr
  intro h
  have he := Quantize.Grid.mem_cell hm z
  rw [h] at he
  exact test (reflect_cell he) (fun h => hu (by linarith only [h])) (fun h => hv (by linarith only [h]))

theorem scalar_reverse (hm : 0 < m) (i : Index m) (x : ℝ) :
    scalar (reverse m i) (-x + (2*(m:ℝ))⁻¹) = scalar i (x + (2*(m:ℝ))⁻¹) := by
  have hm' (j : Index m) : MeasurableSet (Quantize.Grid.index m ⁻¹' {j}) :=
    Quantize.Grid.measurable_index m (measurableSet_singleton _)
  unfold scalar
  rw [← integral_indicator (hm' _),← integral_indicator (hm' _),
    ← integral_sub_left_eq_self _ volume (m:ℝ)⁻¹]
  refine integral_congr_ae ?_
  filter_upwards [reflect_index hm i] with z hz
  simp only [Set.indicator,Set.mem_preimage,Set.mem_singleton_iff,hz,gaussianPDFReal_def]
  have he : (m:ℝ)⁻¹ - z - (-x + (2*(m:ℝ))⁻¹) = -(z - (x + (2*(m:ℝ))⁻¹)) := by
    rw [mul_inv_rev]
    ring
  rw [he,neg_sq]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Restart.Symmetry.Grid
end
