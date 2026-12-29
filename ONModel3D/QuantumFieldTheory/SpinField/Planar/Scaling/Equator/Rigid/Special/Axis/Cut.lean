module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Spike

/-! A bounded portion of the opposite edge may be discarded at any
prescribed cost without changing the affine part of the lower edge. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis

open Filter MeasureTheory Set Strip
open scoped Topology

theorem cut {c K ε a : ℝ} {H Z : ℝ → ℝ} (hc : c ∈ Ioo (0:ℝ) 1)
    (hH : Continuous H) (hl : H 0 = 0) (hr : H 1 = 0)
    (h : ∀ r, Z (top c r) ≤ Z 0 - a * H r) (he : 0 < ε) :
    ∃ δ > (0:ℝ), ∃ g : ℝ → ℝ, Half.Excess (fun _ => 0) g ∧
      totalCost (fun _ => 0) g ≤ ε - a * ∫ r in Ioo (0:ℝ) 1, H r ∧
      ∀ r ∈ Ioo (0:ℝ) 1, ∀ x : ℝ, x ≤ K →
        (δ ≤ |r-c| → x ≤ Z (top c r) - Z 0 + 2*ε) → x ≤ g r + 2*ε := by
  have hg : Continuous (fun r => a * H r) := continuous_const.mul hH
  obtain ⟨B,hB⟩ := (isCompact_Icc (a := 0) (b := 1)).bddAbove_image hg.continuousOn
  obtain ⟨δ,hδ,P,hP,hp,h₀,h₁,hc',hs⟩ := spike hc (abs_nonneg (K+B)) he
  refine ⟨δ,hδ,fun r => P r - a * H r,
    ⟨rfl,continuousOn_const,contDiffAt_const,(hP.sub hg).continuousOn,
      by simp [h₀,hl],by simp [h₁,hr]⟩,?_,?_⟩
  · have ht : (∫ u in Ioo (0:ℝ) 1, folded (fun _ => 0) u) = 0 := by simp [folded]
    rw [totalCost,ht,zero_add,integral_sub
      (hP.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
      (hg.integrableOn_Icc.mono_set Ioo_subset_Icc_self),integral_const_mul]
    exact sub_le_sub hc' le_rfl
  intro r hR x hx hx'
  rcases le_total δ |r-c| with hu | hu
  · linarith only [h r,hx' hu,show 0 ≤ P r from hp r]
  have hb : a * H r ≤ B := hB (mem_image_of_mem _ (Ioo_subset_Icc_self hR))
  linarith only [he,hb,hx,hs r hu,le_abs_self (K+B)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis
