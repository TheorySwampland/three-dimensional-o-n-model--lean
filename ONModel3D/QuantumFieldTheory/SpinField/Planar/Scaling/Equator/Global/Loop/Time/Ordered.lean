module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Ordered.Force
public import UniqueCFT.Entropy.Loop.Fillet.Radius

/-! The work saved on increasing the second radius uses the same pressure
difference on the arc and the ray. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time

open Real Set MeasureTheory
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Shoulder Shoulder.Fillet

variable {S : Finset Sweep.Site → ℝ} {M B β R s t : ℝ}

variable (hs : StripEntropy S M) (hg : Balance S B) (hβ : β ∈ Ioc 0 B)
    (hB : B ≤ 1/2) (hR : 0 < R) (hs₀ : 0 < s) (hst : s ≤ t)

include hs hg hβ hB hR hs₀ hst

private theorem work_diff :
    β * (payment S R s β - payment S R t β) =
      R * radiusWork R β (fun y => fromLeft S R β s β y - fromLeft S R β t β y) := by
  have hb : β ∈ Ioc 0 (1/2:ℝ) := ⟨hβ.1,hβ.2.trans hB⟩
  rw [radiusWork_sub hR hb
      (hg.integrable_left hs.submod hs.site hR hs₀ hβ hβ)
      (hg.integrable_left hs.submod hs.site hR (hs₀.trans_le hst) hβ hβ),
    mul_sub R,radiusWork_payment S R s hb,radiusWork_payment S R t hb,mul_sub]

theorem payment_anti : payment S R t β ≤ payment S R s β := by
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_right _ hβ.1
  rw [work_diff hs hg hβ hB hR hs₀ hst]
  have hn (y : ℝ) : 0 ≤ fromLeft S R β s β y - fromLeft S R β t β y :=
    sub_nonneg.mpr (left_anti hs.submod hs.site ⟨hβ.1,hβ.2.trans_lt hg.angle⟩ hst R β y)
  have hb : β ∈ Ioc 0 (1/2:ℝ) := ⟨hβ.1,hβ.2.trans hB⟩
  apply mul_nonneg hR.le
  unfold radiusWork
  exact add_nonneg (mul_nonneg hR.le (integral_nonneg fun φ =>
    mul_nonneg (sub_nonneg.mpr (cos_le_one φ)) (hn _)))
    (mul_nonneg (tan_half_pos hb).le (integral_nonneg hn))

theorem payment_diff :
    0 ≤ payment S R s β - payment S R t β ∧
      payment S R s β - payment S R t β ≤ R * (force S R s β - force S R t β) := by
  refine ⟨sub_nonneg.mpr (payment_anti hs hg hβ hB hR hs₀ hst),?_⟩
  have hb : β ∈ Ioc 0 (1/2:ℝ) := ⟨hβ.1,hβ.2.trans hB⟩
  have hi := hg.integrable_left hs.submod hs.site hR hs₀ hβ hβ
  have hj := hg.integrable_left hs.submod hs.site hR (hs₀.trans_le hst) hβ hβ
  have hd : IntegrableOn (fun y => fromLeft S R β s β y - fromLeft S R β t β y) (Ioi 0) :=
    hi.sub hj
  have hm := sub_nonneg.mpr (force_anti_right hs hg hβ hR hs₀ hst)
  apply le_of_mul_le_mul_left _ hβ.1
  rw [work_diff hs hg hβ hB hR hs₀ hst,radiusWork_split hR hb hd,integral_sub hi hj,
    mul_left_comm β R]
  apply mul_le_mul_of_nonneg_left _ hR.le
  refine (sub_le_self _ (mul_nonneg hR.le ?_)).trans
    (mul_le_mul_of_nonneg_right (UniqueCFT.Geometry.ArcTail.tangent_le hb.1.le
      (axis_angle_small hb).le) hm)
  refine setIntegral_nonneg measurableSet_Ioc fun φ hφ => ?_
  exact mul_nonneg (filletWeight_nonneg ⟨hβ.1,hβ.2.trans_lt hg.angle⟩ ⟨hφ.1.le,hφ.2⟩)
    (sub_nonneg.mpr (left_anti hs.submod hs.site ⟨hβ.1,hβ.2.trans_lt hg.angle⟩ hst R β _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time
end
