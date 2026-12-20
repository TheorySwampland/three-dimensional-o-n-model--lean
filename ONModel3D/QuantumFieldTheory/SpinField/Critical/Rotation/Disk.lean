module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation.Diamond
public import NonzeroQFT.SpectralDisk
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-! The exact spatial disk in (6). The normalized closed subdisk is
compact inside the logarithmic diamond, uniformly in the positive delay. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation

open MeasureTheory Filter NonzeroQFT NonzeroQFT.SpectralWedge Set Complex
open scoped Topology
open Metric

variable {p : ℝ → ℝ → ℂ} {s ρ : ℝ} {z : ℂ}

def angleSum (s : ℝ) (z : ℂ) : ℝ := |(s+z).arg| + |((s : ℂ)-z).arg|

theorem disk_chart (hs : 0 < s) (hz : z ∈ ball 0 s) :
    0 < ((s:ℂ)+z).re ∧ 0 < ((s:ℂ)-z).re ∧ angleSum s z < Real.pi/2 := by
  have hw := (spectralDiagonalPair_mem_wedge_iff hs z).mpr hz
  have hc : 0 < (Real.sqrt 2)⁻¹ := by positivity
  simpa only [spectralFrequencyWedge,mem_ofPred_eq,spectralDiagonalPair,
    re_ofReal_mul,mul_pos_iff_of_pos_left hc,arg_ofReal_mul hc,angleSum] using hw

theorem angleSum_scale (hs : 0 < s) (z : ℂ) : angleSum 1 (z/s) = angleSum s z := by
  have h₁ : (1 : ℂ) + z/s = (s+z)/s := by
    rw [add_div,div_self (ofReal_ne_zero.mpr hs.ne')]
  have h₂ : (1 : ℂ) - z/s = ((s:ℂ)-z)/s := by
    rw [sub_div,div_self (ofReal_ne_zero.mpr hs.ne')]
  simp only [angleSum,ofReal_one,h₁,h₂,arg_div_ofReal _ hs]

theorem angleSum_inner (hρ : 0 ≤ ρ) (hρ' : ρ < 1) :
    ∃ β, 0 < β ∧ β < Real.pi/2 ∧
      ∀ s : ℝ, 0 < s → ∀ z : ℂ, ‖z‖ ≤ ρ * s → angleSum s z < β := by
  have hsub : closedBall (0 : ℂ) ρ ⊆ ball 0 1 := closedBall_subset_ball hρ'
  have hc : ContinuousOn (angleSum 1) (closedBall 0 ρ) := by
    intro z hz
    obtain ⟨h₁,h₂,_⟩ := disk_chart one_pos (hsub hz)
    have hp : ContinuousAt (fun w : ℂ => ((1:ℝ) : ℂ) + w) z :=
      continuousAt_const.add continuousAt_id
    have hm : ContinuousAt (fun w : ℂ => ((1:ℝ) : ℂ) - w) z :=
      continuousAt_const.sub continuousAt_id
    exact (((continuousAt_arg (mem_slitPlane_iff.mpr (.inl h₁))).comp hp).abs.add
      ((continuousAt_arg (mem_slitPlane_iff.mpr (.inl h₂))).comp hm).abs).continuousWithinAt
  obtain ⟨w,hw,hmax⟩ := (isCompact_closedBall _ _).exists_isMaxOn
    ⟨0,mem_closedBall_self hρ⟩ hc
  obtain ⟨β,hβ,hb⟩ := exists_between (disk_chart one_pos (hsub hw)).2.2
  have h₀ : 0 ≤ angleSum 1 w := add_nonneg (abs_nonneg _) (abs_nonneg _)
  refine ⟨β,h₀.trans_lt hβ,hb,fun s hs z hz => ?_⟩
  rw [← angleSum_scale hs]
  apply lt_of_le_of_lt (hmax ?_) hβ
  rw [mem_closedBall,dist_zero_right,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hs]
  exact (div_le_iff₀ hs).mpr hz

def diskChart (s : ℝ) (z : ℂ) : ℂ × ℂ :=
  (Complex.log (s+z),Complex.log ((s:ℂ)-z))

def diskValue (p : ℝ → ℝ → ℂ) (s : ℝ) (z : ℂ) : ℂ := diamondValue p (diskChart s z)

theorem Cross.disk_diff (h : Cross rightPlane p) (hs : 0 < s) :
    DifferentiableOn ℂ (diskValue p s) (ball 0 s) := by
  apply h.diamond_diff.comp (f := diskChart s)
  · intro z hz
    obtain ⟨h₁,h₂,_⟩ := disk_chart hs hz
    have hp : DifferentiableAt ℂ (fun w : ℂ => (s:ℂ) + w) z :=
      (differentiableAt_const _).add differentiableAt_id
    have hm : DifferentiableAt ℂ (fun w : ℂ => (s:ℂ) - w) z :=
      (differentiableAt_const _).sub differentiableAt_id
    exact (((differentiableAt_log (mem_slitPlane_iff.mpr (.inl h₁))).comp z hp).prodMk
      ((differentiableAt_log (mem_slitPlane_iff.mpr (.inl h₂))).comp z hm)).differentiableWithinAt
  · intro z hz
    simpa only [diskChart,logDiamond,mem_ofPred_eq,log_im,angleSum] using (disk_chart hs hz).2.2

theorem Cross.disk_real (h : Cross rightPlane p) {x : ℝ} (hx : |x| < s) :
    diskValue p s x = p (s+x) (s-x) := by
  have hp : 0 < s+x := by linarith [(abs_lt.mp hx).1]
  have hm : 0 < s-x := sub_pos.mpr (abs_lt.mp hx).2
  rw [diskValue,diskChart,← ofReal_add,← ofReal_sub,← ofReal_log hp.le,← ofReal_log hm.le,
    h.diamond_real,Real.exp_log hp,Real.exp_log hm]

theorem Cross.disk_bound (h : Cross rightPlane p) (hρ : 0 ≤ ρ) (hρ' : ρ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ, 0 < s → ∀ z : ℂ, ‖z‖ ≤ ρ * s → ‖diskValue p s z‖ ≤ C := by
  obtain ⟨β,hβ,hb,ha⟩ := angleSum_inner hρ hρ'
  obtain ⟨C,hC,hbound⟩ := h.inner_bound hβ hb
  refine ⟨C,hC,fun s hs z hz => hbound _ ?_⟩
  simpa only [diskChart,logDiamond,mem_ofPred_eq,log_im,angleSum] using ha s hs z hz

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation
end
