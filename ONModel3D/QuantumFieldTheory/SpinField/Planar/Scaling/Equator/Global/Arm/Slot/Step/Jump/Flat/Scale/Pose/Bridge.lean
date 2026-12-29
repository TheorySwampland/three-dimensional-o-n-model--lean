module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Scale.Pose.Right
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith

/-! Passing both horizontal cuts to infinity keeps the open seam.
Only the positive branch of the profile uses the second cotangent. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Scale.Pose

open MeasureTheory Filter Real Set
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open TwoSided

variable {S : Finset Sweep.Site → ℝ} {M b N t A r l : ℝ}

open Incidence
open scoped Topology

private theorem branch (hb : b ∈ Ioc (0:ℝ) (1/100)) (ht : t ∈ Icc (1/10:ℝ) (1/5))
    (x y : ℝ) :
    Path.bend b N t y < x ↔
      y < x*tan t ∧ y*cos (t-b) - x*sin (t-b) < N*sin b := by
  have hct : 0 < cos t := cos_pos_of_mem_Ioo
    ⟨by linarith only [ht.1,pi_gt_three],by linarith only [ht.2,pi_gt_three]⟩
  have hst : 0 < sin t := sin_pos_of_pos_of_lt_pi (by linarith only [ht.1])
    (by linarith only [ht.2,pi_gt_three])
  have hsd : 0 < sin (t-b) := sin_pos_of_pos_of_lt_pi (by linarith only [ht.1,hb.2])
    (by linarith only [ht.2,hb.1,pi_gt_three])
  rw [Path.bend,max_lt_iff,cot_eq_cos_div_sin,← mul_div_assoc,div_lt_iff₀ hst,
    div_lt_iff₀ hsd,tan_eq_sin_div_cos,← mul_div_assoc,lt_div_iff₀ hct]
  exact and_congr Iff.rfl (by constructor <;> intro h <;> linarith only [h])

theorem truncate_eq (hb : b ∈ Ioc (0:ℝ) (1/100)) (ht : t ∈ Icc (1/10:ℝ) (1/5))
    (hr : 0 < r) {T H' : ℝ} (hT : 0 < T) (hH : 0 < H') (N : ℝ) :
    J T H' (tan (t-b)) r (Path.bend b N t) =
      body b N t r ∩ {z : ℂ | z.im ∈ Ioo (-T) H'} := by
  ext z
  have hd : 0 ≤ tan (t-b) := (tan_pos_of_pos_of_lt_pi_div_two
    (by linarith only [ht.1,hb.2]) (by linarith only [ht.2,hb.1,pi_gt_three])).le
  have hct := tan_pos_of_pos_of_lt_pi_div_two
    (by linarith only [ht.1] : 0 < t) (by linarith only [ht.2,pi_gt_three])
  simp only [J,D,U,mem_union,body,mem_inter_iff,mem_ofPred_eq,mem_Ioo,branch hb ht]
  constructor
  · rintro (⟨h₁,h₂,h₃⟩|⟨h₁,h₂,h₃,h₄⟩)
    · exact ⟨⟨h₃,.inl h₂,h₂.ne⟩,h₁,h₂.trans hH⟩
    have hp := pos_of_mul_pos_left (h₁.trans h₃) hct.le
    exact ⟨⟨by linarith only [hr,hp,mul_nonneg hd h₁.le],.inr ⟨h₃,h₄⟩,h₁.ne'⟩,(neg_neg_of_pos hT).trans h₁,h₂⟩
  rintro ⟨⟨hw,hz,he⟩,h₁,h₂⟩
  rcases lt_or_gt_of_ne he with hy|hy
  · exact .inl ⟨h₁,hy,hw⟩
  exact .inr ⟨hy,h₂,hz.resolve_left hy.not_gt⟩

theorem finite_limit (hs : StripEntropy S M) (hb : b ∈ Ioc (0:ℝ) (1/100))
    (ht : t ∈ Icc (1/10:ℝ) (1/5)) (hr : 0 < r) (_hl : l ∈ Ioo 0 N) :
    Tendsto (fun T : ℝ => inside S (J T T (tan (t-b)) r (Path.bend b N t)) (Path.ray t l))
      atTop (𝓝 (H S b r N t l)) := by
  have hf : Measurable (Path.bend b N t) := by
    unfold Path.bend
    fun_prop
  refine tendsto_inside hs.submod hs.site (fun _ => measurable_J _ _ _ _ hf) ?_ ?_ _
  · filter_upwards [eventually_gt_atTop 0] with T hT
    rw [truncate_eq hb ht hr hT hT]
    exact inter_subset_left
  intro z hz
  filter_upwards [eventually_gt_atTop 0,eventually_gt_atTop (-z.im),eventually_gt_atTop z.im]
    with T hT hu hv
  rw [truncate_eq hb ht hr hT hT]
  exact ⟨hz,neg_lt.mp hu,hv⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Scale.Pose
end
