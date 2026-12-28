module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Height.Motion

/-! Choose the common span of the shell translations after the
finite height grid has been fixed. The initial box is enlarged only
in the negative direction. Its volume costs at most a factor of two. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Height

open MeasureTheory Filter Set
open scoped ENNReal Topology

theorem measurable_base (ι : Type) [Fintype ι] (δ : ℝ) :
    MeasurableSet (base ι δ) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Icc

theorem volume_base (ι : Type) [Fintype ι] {δ : ℝ} (hd : 0 ≤ δ) :
    volume (base ι δ) = ENNReal.ofReal ((1+δ) ^ Fintype.card ι) := by
  rw [base,volume_pi,Measure.pi_pi, ENNReal.ofReal_pow (by positivity)]
  simp [Real.volume_Icc]

theorem choose_span (ι : Type) [Fintype ι] :
    ∃ δ M : ℝ, δ ∈ Set.Ioc (0:ℝ) 1 ∧ 3 ≤ M ∧ 1 / M ≤ δ ∧ volume (base ι δ) ≤ 2 := by
  have hc : Continuous (fun δ : ℝ => (1 + δ) ^ Fintype.card ι) := by fun_prop
  have he : ∀ᶠ δ in 𝓝[>] (0:ℝ), (1 + δ) ^ Fintype.card ι < 2 :=
    (hc.continuousWithinAt.tendsto.eventually (gt_mem_nhds (by simp)))
  obtain ⟨δ,hδ,hp⟩ := ((eventually_mem_set.mpr
    (Ioc_mem_nhdsGT (zero_lt_one' ℝ))).and he).exists
  let M := max 3 (1 / δ)
  refine ⟨δ,M,hδ,le_max_left ..,?_,?_⟩
  · rw [div_le_iff₀ (show 0 < M by unfold M; positivity)]
    exact (div_mul_cancel₀ (1:ℝ) hδ.1.ne').symm.le.trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hδ.1.le) |>.trans_eq (mul_comm ..)
  rw [volume_base ι hδ.1.le]
  exact (ENNReal.ofReal_le_ofReal hp.le).trans_eq (by norm_num)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Height
end
