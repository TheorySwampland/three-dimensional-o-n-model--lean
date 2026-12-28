module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Cone

/-! Split a restricted plane vector into its two nonnegative parts.
Each part is bounded by the original norm and pairs only with the
restriction of the reference. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk

open Filter MeasureTheory StatisticalMechanics PhaseDiagram Function
open scoped Classical InnerProductSpace Topology
open Wall (Observable vacuum)
open Transfer (plane)
open Rank (Patch element coord bottom)
open FixedCenter.Large.Projection (lift inner_lift)

variable {h : ℕ}

namespace Cone

open Positive.Cross (Space)

variable {s : Set (SpinConfiguration 2)} (hs : MeasurableSet s)

def part (v : Space) : Space := ((Lp.memLp v).indicator hs.nullMeasurableSet).toLp _

theorem part_ae (v : Space) : ⇑(part hs v) =ᵐ[vacuum] s.indicator v :=
  MemLp.coeFn_toLp _

theorem part_norm (v : Space) : ‖part hs v‖^2 = Domination.mass v s := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def,Domination.mass,← integral_indicator hs]
  refine integral_congr_ae ?_
  filter_upwards [part_ae hs v] with σ he
  rw [real_inner_self_eq_norm_sq,he]
  by_cases h : σ ∈ s <;> simp [h]

def plus (v : Space) := Lp.posPart (part hs v)

theorem plus_ae (v : Space) : ⇑(plus hs v) =ᵐ[vacuum] fun σ => max (s.indicator v σ) 0 := by
  filter_upwards [Lp.coeFn_posPart (part hs v),part_ae hs v] with σ hp ht
  rw [plus,hp,ht]

theorem plus_nonneg (v : Space) : 0 ≤ᵐ[vacuum] ⇑(plus hs v) := by
  filter_upwards [plus_ae hs v] with σ he
  rw [he]
  exact le_max_right ..

theorem plus_le (v : Space) : ‖plus hs v‖ ≤ ‖v‖ := by
  refine Lp.norm_le_norm_of_ae_le ?_
  filter_upwards [plus_ae hs v] with σ he
  rw [he,Real.norm_eq_abs,abs_of_nonneg (le_max_right ..),Real.norm_eq_abs]
  by_cases h : σ ∈ s
  · rw [Set.indicator_of_mem h]
    exact max_le (le_abs_self _) (abs_nonneg _)
  simp [h]

theorem plus_part (v w : Space) : ⟪plus hs v,w⟫_ℝ = ⟪plus hs v,part hs w⟫_ℝ := by
  rw [L2.inner_def,L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [part_ae hs w,plus_ae hs v] with σ hw hv
  rw [hw,hv]
  by_cases h : σ ∈ s <;> simp [h]

theorem difference (v : Space) : plus hs v - plus hs (-v) = part hs v := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_sub (plus hs v) (plus hs (-v)),plus_ae hs v,plus_ae hs (-v),
    Lp.coeFn_neg v,part_ae hs v] with σ h₁ h₂ h₃ h₄ h₅
  rw [h₁,Pi.sub_apply,h₂,h₃,h₅]
  by_cases he : σ ∈ s
  · simp only [Set.indicator_of_mem he,h₄,Pi.neg_apply]
    rcases le_total 0 (v σ) with h | h
    · rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h),sub_zero]
    rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h),zero_sub,neg_neg]
  simp [he]

theorem parts (v : Space) :
    Domination.mass v s = ⟪plus hs v,v⟫_ℝ - ⟪plus hs (-v),v⟫_ℝ := by
  rw [plus_part hs v v,plus_part hs (-v) v,← inner_sub_left,difference,
    real_inner_self_eq_norm_sq,part_norm]

end Cone

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk
end
