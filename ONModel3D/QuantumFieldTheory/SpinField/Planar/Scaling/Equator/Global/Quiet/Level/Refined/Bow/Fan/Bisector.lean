module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Fan.Negative
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Fan.Scene
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Incidence data for the three disks at the two reference
points. The middle and a neighbouring score vanish. The remaining
score has a sign determined by the direction of the bisector. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Fan

open Real Set Metric

variable {θ d t b r : ℝ} {k : ℝ → ℝ}

namespace Crossing

theorem meet_start (hk : Crossing θ d t k) (h : Data θ d r) (b : ℝ) :
    let x := (notch θ d b t k).start r
    score θ d r x b = 0 ∧ score θ d r x (b-2*t) = 0 ∧
      score θ d r x (b+2*t) = -(8*offset θ d r*sin t^2*cos t*k r) := by
  have he : score θ d r ((notch θ d b t k).start r) b = 0 := by
    rw [score,power,hk.start h,sub_self]
  refine ⟨he,(start_eq ..).symm.trans he,?_⟩
  have hv := right_gap θ d r b t ((notch θ d b t k).start r)
  rw [he,start_along,start_across] at hv
  linarith only [hv]

theorem meet_finish (hk : Crossing θ d t k) (h : Data θ d r) (b : ℝ) :
    let x := (notch θ d b t k).finish r
    score θ d r x b = 0 ∧ score θ d r x (b+2*t) = 0 ∧
      score θ d r x (b-2*t) = -(8*offset θ d r*sin t^2*cos t*k r) := by
  have he : score θ d r ((notch θ d b t k).finish r) b = 0 := by
    rw [score,power,hk.finish h,sub_self]
  refine ⟨he,(finish_eq ..).symm.trans he,?_⟩
  have hv := left_gap θ d r b t ((notch θ d b t k).finish r)
  rw [he,finish_along,finish_across] at hv
  linarith only [hv]

theorem meet_union (hk : Crossing θ d t k) (h : Data θ d r) (ht : t ∈ Ioc 0 (π/2))
    (hp : 0 < k r) (b : ℝ) :
    let f (P : ℝ → Prop) := P (b-2*t) ∨ P (b+2*t)
    MeetsAt θ d r f ((notch θ d b t k).start r) ∧
    MeetsAt θ d r f ((notch θ d b t k).finish r) := by
  have hc := cos_nonneg_of_mem_Icc (show t ∈ Icc (-(π/2)) (π/2) from
    ⟨by linarith only [ht.1,pi_pos],ht.2⟩)
  have ho := h.offset_bounds.1
  have hn : -(8*offset θ d r*sin t^2*cos t*k r) ≤ 0 := neg_nonpos.mpr (by positivity)
  obtain ⟨_,ha,ha'⟩ := hk.meet_start h b
  obtain ⟨_,hb,hb'⟩ := hk.meet_finish h b
  exact ⟨⟨fun he => he.elim ha.le.not_gt (ha'.le.trans hn).not_gt,.inl ha.ge⟩,
    ⟨fun he => he.elim (hb'.le.trans hn).not_gt hb.le.not_gt,.inr hb.ge⟩⟩

theorem meet_inter (hk : Crossing θ d t k) (h : Data θ d r) (ht : t ∈ Ioc 0 (π/2))
    (hp : k r < 0) (b : ℝ) :
    let f (P : ℝ → Prop) := P (b-2*t) ∧ P (b+2*t)
    MeetsAt θ d r f ((notch θ d b t k).start r) ∧
    MeetsAt θ d r f ((notch θ d b t k).finish r) := by
  have hc := cos_nonneg_of_mem_Icc (show t ∈ Icc (-(π/2)) (π/2) from
    ⟨by linarith only [ht.1,pi_pos],ht.2⟩)
  have ho := h.offset_bounds.1
  have hn : 0 ≤ -(8*offset θ d r*sin t^2*cos t*k r) :=
    neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (by positivity) hp.le)
  obtain ⟨_,ha,ha'⟩ := hk.meet_start h b
  obtain ⟨_,hb,hb'⟩ := hk.meet_finish h b
  exact ⟨⟨fun he => ha.le.not_gt he.1,ha.ge,hn.trans ha'.ge⟩,
    ⟨fun he => hb.le.not_gt he.2,hn.trans hb'.ge,hb.ge⟩⟩

end Crossing

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Fan
end
