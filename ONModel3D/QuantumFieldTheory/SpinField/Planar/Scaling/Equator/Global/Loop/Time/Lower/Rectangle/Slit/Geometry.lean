module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Buffer.Slit
public import UniqueCFT.Entropy.Contact.Region
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! The cap and the conditioning disk lie in one fixed enlargement.
The retained part scales with the disk radius at fixed relative width. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Seam

open Set Metric
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Arm.Slot
open Arm.Buffer (cap)
open scoped Pointwise

theorem disk (r : ℝ) : D r = ball (0 : ℂ) r := by
  simpa only [D,Complex.ofReal_zero] using tube_singleton r 0

theorem magnify_ball_zero {N : ℝ} (hN : 0 < N) (r : ℝ) :
    magnify N (ball (0 : ℂ) r) = ball 0 (N*r) := by
  rw [magnify,Metric.smul_image_ball hN.ne',smul_zero,Real.norm_eq_abs,abs_of_pos hN]

theorem keep_subset (r e : ℝ) : keep r e ⊆ D r :=
  union_subset inter_subset_left inter_subset_left

theorem keep_scale {N : ℝ} (hN : 0 < N) (r e : ℝ) :
    magnify N (keep r e) = keep (N*r) e := by
  ext z
  obtain ⟨w,rfl⟩ := (MulAction.surjective₀ hN.ne' : Function.Surjective (N • · : ℂ → ℂ)) z
  change N • w ∈ N • keep r e ↔ N • w ∈ keep (N*r) e
  rw [smul_mem_smul_set_iff₀ hN.ne']
  have hD : N • w ∈ D (N*r) ↔ w ∈ D r := by
    rw [disk,disk,← magnify_ball_zero hN]
    exact smul_mem_smul_set_iff₀ hN.ne' _ _
  simp only [keep,mem_union,K,L,mem_inter_iff,mem_ofPred_eq,hD,
    Complex.smul_re,smul_eq_mul,show e*(N*r) = N*(e*r) by ring,
    ← mul_neg,mul_le_mul_iff_right₀ hN]

theorem cap_subset {r : ℝ} (hr : 0 < r) : cap r (1/2) ⊆ ball (0 : ℂ) (4*r) := by
  intro z hz
  have h := mem_strip.mp hz.1
  rw [mem_ball,dist_zero_right]
  refine (Complex.norm_le_abs_re_add_abs_im z).trans_lt ?_
  have hRe : |z.re| < (1/2)*r := abs_lt.mpr ⟨h.2.1,h.2.2⟩
  linarith only [hRe,h.1,hr]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Seam
end
