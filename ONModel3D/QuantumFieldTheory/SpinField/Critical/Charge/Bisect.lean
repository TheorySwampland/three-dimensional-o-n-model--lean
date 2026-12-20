module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Median
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! Rotating a median normal in a prescribed plane bisects both volume
and the first integral. The side with larger second integral preserves
both averages. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Needle

open MeasureTheory Set Filter
open scoped Topology InnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u w v : E}

def arc (u w : E) (s : ℝ) := Real.cos s • u + Real.sin s • w

theorem continuous_arc (u w : E) : Continuous (arc u w) :=
  (Real.continuous_cos.smul continuous_const).add (Real.continuous_sin.smul continuous_const)

theorem arc_norm (hu : ‖u‖ = 1) (hw : ‖w‖ = 1) (huw : ⟪u,w⟫_ℝ = 0) (s : ℝ) :
    ‖arc u w s‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one,arc,norm_add_sq_real,norm_smul,norm_smul,
    real_inner_smul_left,inner_smul_right,hu,hw,huw,Real.norm_eq_abs,Real.norm_eq_abs]
  simp only [mul_one,mul_zero,add_zero,sq_abs,Real.cos_sq_add_sin_sq,one_pow]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {K : Set E} {f g : E → ℝ}

theorem Body.halve_first (hk : Body K) (hf : IntegrableOn f K)
    (hu : ‖u‖ = 1) (hw : ‖w‖ = 1) (huw : ⟪u,w⟫_ℝ = 0) :
    ∃ s : ℝ, (∫ x in cut K (arc u w s) (hk.median (arc u w s)), f x) =
      (∫ x in K, f x) / 2 := by
  let F := fun s => ∫ x in cut K (arc u w s) (hk.median (arc u w s)), f x
  have hn (s : ℝ) : arc u w s ≠ 0 := norm_ne_zero_iff.mp (by rw [arc_norm hu hw huw]; norm_num)
  have hc : Continuous F := by
    apply continuous_iff_continuousAt.mpr
    intro s
    exact (continuousAt_cut (hn s) _ hf).comp
      (f := fun t => (arc u w t,hk.median (arc u w t)))
      ((continuous_arc u w).continuousAt.prodMk
        ((hk.continuousAt_median (hn s)).comp (continuous_arc u w).continuousAt))
  have h0 : arc u w 0 = u := by simp [arc]
  have hπ : arc u w Real.pi = -u := by simp [arc]
  have hnu : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; norm_num)
  have hsum : F 0 + F Real.pi = ∫ x in K, f x := by
    unfold F
    rw [h0,hπ,hk.median_neg hnu,integral_cut_add hnu _ hf]
  have he : (∫ x in K, f x) / 2 ∈ F '' Icc 0 Real.pi := by
    rcases le_total (F 0) (F Real.pi) with h|h
    · exact intermediate_value_Icc Real.pi_pos.le hc.continuousOn ⟨by linarith,by linarith⟩
    · exact intermediate_value_Icc' Real.pi_pos.le hc.continuousOn ⟨by linarith,by linarith⟩
  obtain ⟨s,_,hs⟩ := he
  exact ⟨s,hs⟩

theorem Body.bisect (hk : Body K) (hf : IntegrableOn f K) (hg : IntegrableOn g K)
    (hu : ‖u‖ = 1) (hw : ‖w‖ = 1) (huw : ⟪u,w⟫_ℝ = 0) :
    ∃ (v : E) (b : ℝ), (∃ r t : ℝ, v = r • u + t • w) ∧ ‖v‖ = 1 ∧ Median K v b ∧
      (∫ x in K, f x) / 2 = (∫ x in cut K v b, f x) ∧
      (∫ x in K, g x) / 2 ≤ ∫ x in cut K v b, g x := by
  obtain ⟨s,hs⟩ := hk.halve_first hf hu hw huw
  have hn := arc_norm hu hw huw s
  have hv : arc u w s ≠ 0 := norm_ne_zero_iff.mp (by rw [hn]; norm_num)
  have hm := hk.is_median hv
  by_cases h : (∫ x in K, g x) / 2 ≤ ∫ x in cut K (arc u w s) (hk.median (arc u w s)), g x
  · exact ⟨_,_,⟨Real.cos s,Real.sin s,rfl⟩,hn,hm,hs.symm,h⟩
  · refine ⟨-arc u w s,-hk.median (arc u w s),
      ⟨-Real.cos s,-Real.sin s,by rw [arc,neg_add,neg_smul,neg_smul]⟩,
      (norm_neg _).trans hn,hm.opposite hk hv,?_,?_⟩
    · linarith [integral_cut_add hv (hk.median (arc u w s)) hf]
    · linarith [integral_cut_add hv (hk.median (arc u w s)) hg]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Needle
end
