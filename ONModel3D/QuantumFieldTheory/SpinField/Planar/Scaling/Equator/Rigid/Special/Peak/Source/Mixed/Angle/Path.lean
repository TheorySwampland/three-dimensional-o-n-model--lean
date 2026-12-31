module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Mixed.Angle.Chart

/-! The positive imaginary ray joins the two copies of the diagonal
germ. The negative ray then follows by changing the sign. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed.Angle

open Complex Filter Set
open scoped Classical Topology

variable {f : ℂ → ℂ} {t : ℂ}

def right (f : ℂ → ℂ) (t : ℂ) := normal f (ratio t)

theorem Slice.right_analytic (h : Slice f) (ht : 0 ≤ t.re) (hn : t ≠ 0) :
    AnalyticAt ℂ (right f) t :=
  (h.normal_analytic (ratio_mem ht hn)).comp (ratio_analytic (add_ne ht))

theorem Slice.cross (h : Slice f) : right f =ᶠ[𝓝 I] fun z => right f (-z) := by
  have ht : Tendsto ratio (𝓝 I) (𝓝 1) := by
    simpa only [ratio_I] using (ratio_analytic (add_ne (t := I) (by simp))).continuousAt.tendsto
  filter_upwards [ht.eventually h.reciprocal_germ] with z hz
  rw [right,right,ratio_neg]
  exact hz

theorem Slice.upward (h : Slice f) {r : ℝ} (hr : 0 < r) :
    right f =ᶠ[𝓝 (I*r)] fun z => right f (-z) := by
  let S := (fun r : ℝ => I*(r:ℂ)) '' Set.Ioi 0
  have hs : IsPreconnected S := isPreconnected_Ioi.image _
    (continuous_const.mul continuous_ofReal).continuousOn
  have hz (z : ℂ) (hz : z ∈ S) : z.re = 0 ∧ z ≠ 0 := by
    obtain ⟨s,hs,rfl⟩ := hz
    exact ⟨by simp, mul_ne_zero I_ne_zero (ofReal_ne_zero.mpr (show 0 < s from hs).ne')⟩
  have h₁ : I ∈ S := ⟨1,one_pos,by simp⟩
  refine along hs (fun z h' => h.right_analytic (hz z h').1.ge (hz z h').2)
    (fun z h' => ?_) h₁ ⟨r,hr,rfl⟩ h.cross
  exact (h.right_analytic (t := -z) (by rw [neg_re,(hz z h').1,neg_zero])
    (neg_ne_zero.mpr (hz z h').2)).comp analyticAt_id.neg

theorem Slice.seam (h : Slice f) (hr : t.re = 0) (ht : t ≠ 0) :
    right f =ᶠ[𝓝 t] fun z => right f (-z) := by
  have he : I*(t.im:ℂ) = t := Complex.ext (by simp [hr]) (by simp)
  rcases lt_trichotomy t.im 0 with hn|hn|hn
  · have hu := h.upward (neg_pos.mpr hn)
    rw [ofReal_neg,mul_neg,he] at hu
    filter_upwards [(continuous_neg.tendsto t).eventually hu] with z hz
    exact (congrArg (right f) (neg_neg z).symm).trans hz.symm
  · exact (ht (Complex.ext hr hn)).elim
  simpa only [he] using h.upward hn

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed.Angle
end
