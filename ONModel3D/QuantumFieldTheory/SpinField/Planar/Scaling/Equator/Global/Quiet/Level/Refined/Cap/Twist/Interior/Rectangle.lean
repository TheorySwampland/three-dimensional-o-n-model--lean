module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Interior.Barrier
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Quarter.Power
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The scalar estimate needs continuity on the closed strip and holomorphy only on its interior. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Interior

open Complex Set Metric Bornology
open scoped Real Topology
open Stress.Fixed.Construction.Mesh.Rotation.Seam
  (multiplier differentiable_multiplier norm_multiplier)

variable {a B k : ℝ} {F : ℂ → ℂ}

open UniqueCFT.Modular.Borchers (strip)
local notation "D" => Ioo (-1:ℝ) 1 ×ℂ Ioo 0 π
local notation "mid" => ((π/2:ℝ):ℂ)*I

theorem boundary (ha : 0 ≤ a) (hB : 0 ≤ B)
    (hf : ∀ z ∈ strip, ‖F z‖ ≤ B)
    (hb : ∀ x : ℝ, |x| ≤ 1 → ‖F x‖ ≤ B * Real.exp (-a))
    (z : ℂ) (hz : z ∈ frontier D) :
    ‖F z * multiplier (π/2) a z‖ ≤ B * ceiling a := by
  have hw := neg_lt_self (one_pos : (0:ℝ) < 1)
  have hh := frontier_subset_closure hz
  rw [closure_reProdIm,closure_Ioo hw.ne,closure_Ioo Real.pi_pos.ne] at hh
  by_cases h : z.im = 0
  · apply base ha hB z h
    have he : (z.re:ℂ) = z := by
      simpa only [h,ofReal_zero,zero_mul,add_zero] using re_add_im z
    exact he ▸ hb z.re (abs_le.mpr hh.1)
  apply edge ha hB z _ (hf z hh.2)
  rw [frontier_reProdIm,frontier_Ioo Real.pi_pos,frontier_Ioo hw] at hz
  rcases hz with hz|hz
  · exact Or.inl ((show z.im = 0 ∨ z.im = π from hz.2).resolve_left h)
  exact Or.inr hz.1

theorem scalar (hk : 1 ≤ k) (hB : 0 ≤ B)
    (hd : DifferentiableOn ℂ F UniqueCFT.Modular.Borchers.interior)
    (hc : ContinuousOn F strip) (hf : ∀ z ∈ strip, ‖F z‖ ≤ B)
    (hb : ∀ x : ℝ, |x| ≤ 1 → ‖F x‖ ≤ B * Real.exp (-(rate*k))) :
    ‖F mid‖ ≤ B * Real.exp (-2*k) := by
  have hw := neg_lt_self (one_pos : (0:ℝ) < 1)
  have hD : closure D = Icc (-1:ℝ) 1 ×ℂ Icc 0 π := by
    rw [closure_reProdIm,closure_Ioo hw.ne,closure_Ioo Real.pi_pos.ne]
  have hsub : closure D ⊆ strip := by
    rw [hD]
    exact fun _ hz => hz.2
  have hi : mid ∈ closure D := by
    rw [hD,mem_reProdIm,mul_I_re,mul_I_im,ofReal_im,ofReal_re,neg_zero]
    exact ⟨⟨by norm_num,zero_le_one⟩,(half_pos Real.pi_pos).le,half_le_self Real.pi_pos.le⟩
  have hm := differentiable_multiplier (π/2) (rate*k)
  have hiD : D ⊆ UniqueCFT.Modular.Borchers.interior := fun _ hz => hz.2
  have hh : DiffContOnCl ℂ (fun z => F z * multiplier (π/2) (rate*k) z) D :=
    ⟨(hd.mono hiD).mul hm.differentiableOn,
      (hc.mono hsub).mul hm.continuous.continuousOn⟩
  have hk' := zero_le_one.trans hk
  have ha := mul_nonneg (zero_le_one.trans rate_ge) hk'
  have he := norm_le_of_forall_mem_frontier_norm_le
    ((isBounded_Ioo _ _).reProdIm (isBounded_Ioo _ _)) hh (boundary ha hB hf hb) hi
  rw [norm_mul,norm_multiplier,mul_I_re,mul_I_im,ofReal_im,ofReal_re,
    neg_zero,mul_zero,Real.cos_zero,mul_one] at he
  apply le_of_mul_le_mul_right _ (Real.exp_pos (rate*k*Real.exp (-(π/2*(π/2)))))
  refine he.trans ?_
  rw [mul_assoc,← Real.exp_add,ceiling]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hB
  have hd' := mul_le_mul_of_nonneg_right decay hk'
  unfold gain at hd'
  linarith only [hd']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Interior
end
