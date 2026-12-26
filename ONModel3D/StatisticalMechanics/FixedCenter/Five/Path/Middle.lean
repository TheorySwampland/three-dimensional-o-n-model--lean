module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Path.Shift
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Axis.Result

/-! Moving the quadratic field between the planes pays the radial fourth harmonic. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Path

open MeasureTheory LeeYang PhaseDiagram Finset
open Moderate.Coupling (tableSum tableSum_pos complement integral_complement)
open Moderate.Exchange (tableRatio tableGain one_le_tableRatio continuous_tableRatio)
open scoped unitInterval

variable {V E : Type} [Fintype V] [Fintype E] {d : V → ℝ} {u v : E → V} {J s : E → ℝ}
  {f g : (V → ℝ) → ℝ}

open Split Transport
variable {U W : (V → ℝ) → ℝ} {t a k L D : ℝ}

def radial (d w : V → ℝ) := ∑ i, four (w i) ((d-w) i)
def gap (d w : V → ℝ) := ∑ i, (w i - (d-w) i)

theorem radial_cont (d : V → ℝ) : Continuous (radial d) := by
  unfold radial four
  fun_prop

theorem gap_cont (d : V → ℝ) : Continuous (gap d) := by
  unfold gap
  fun_prop

theorem field_nonneg (h : Box d) (hJ : ∀ e, 0 ≤ J e) (ha : 0 ≤ a) :
    0 ≤ avg d (force u v J d a) (radial d) := by
  have hw := force_weight u v J d a
  rw [avg,hw.integral h (radial_cont d).continuousOn]
  exact div_nonneg (Axis.radial_nonneg hJ ⟨fun i => (h.pos i).le,h.small⟩ ha) (hw.mass_pos h).le

theorem field_dual (h : Box d) (hJ : ∀ e, 0 ≤ J e) (ha : 0 ≤ a)
    (hf : Continuous f) (hg : Continuous g)
    (hfg : ∀ w ∈ Set.Icc 0 d, ∀ y ∈ Set.Icc 0 d, f w - g y ≤ ∑ i, (w i - y i)^4) :
    avg d (force u v J d a) f - avg d (force u v J d a) (fun w => g (d-w)) ≤
      4096 * avg d (force u v J d a) (radial d) := by
  have hw := force_weight u v J d a
  have hu := Axis.dual (u := u) (v := v) hJ ⟨fun i => (h.pos i).le,h.small⟩ ha hf hg hfg
  rw [← hw.avg_flip h hg,avg,avg,avg,hw.integral h hf.continuousOn,
    hw.flip.integral h hg.continuousOn,hw.integral h (radial_cont d).continuousOn,
    mass_flip d hw.cont,← sub_div,← mul_div_assoc]
  simp only [force,base_flip,radial]
  exact div_le_div_of_nonneg_right hu (hw.mass_pos h).le

theorem field_cap (h : Box d) (hJ : ∀ e, 0 ≤ J e) (ha : 0 ≤ a)
    (hk : 0 < k) (hf : Continuous f) (hg : Continuous g)
    (hfg : ∀ w ∈ Set.Icc 0 d, ∀ y ∈ Set.Icc 0 d, f w + g y ≤ cost (shift k) (w,y)) :
    2 * avg d (force u v J d a) (cap d f) +
      2 * avg d (force u v J d a) (cap d (fun x => g (d-x))) ≤
      4096 * avg d (force u v J d a) (radial d) / k^2 := by
  let W := cap d (fun x => g (d-x))
  have hc : Continuous W := cap_cont d (hg.comp (continuous_const.sub continuous_id))
  have h₁ := field_dual (u := u) (v := v) (f := fun w => k^2 * (2 * cap d f w))
    (g := fun w => -(k^2 * (2 * W (d-w)))) h hJ ha
    (continuous_const.mul (continuous_const.mul (cap_cont d hf)))
    (continuous_const.mul (continuous_const.mul
      (hc.comp (continuous_const.sub continuous_id)))).neg (by
        intro w _ y _
        rw [sub_neg_eq_add,← mul_add]
        exact cap_fourth h hk.le hf hg hfg w y)
  simp only [sub_sub_cancel,avg_neg,avg_mul] at h₁
  rw [le_div_iff₀ (sq_pos_of_pos hk)]
  unfold W at h₁
  linarith only [h₁]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Path
end
