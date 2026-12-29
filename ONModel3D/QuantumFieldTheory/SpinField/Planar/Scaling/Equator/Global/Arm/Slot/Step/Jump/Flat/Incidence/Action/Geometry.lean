module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Incidence.Action.Definition
import Mathlib.Tactic.Positivity

/-! The advancing region is bounded by its endpoint graphs.
Only finitely many affine pieces are visible at a fixed time. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Incidence

open MeasureTheory Set Filter Real
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open TwoSided

variable {S : Finset Sweep.Site → ℝ} {b T H m A B p q : ℝ}
    {f : ℝ → ℝ → ℝ} {mark : ℂ → ℝ} {z : ℂ}

theorem Profile.bound {g : ℝ → ℝ} (h : Profile H g) :
    ∃ L : ℝ, ∀ y ∈ Ioo 0 H, |g y| ≤ L := by
  obtain ⟨P,hP⟩ := h.2
  refine ⟨∑ i ∈ P, (|i.1| + |i.2| * |H|),fun y hy => ?_⟩
  obtain ⟨i,hi,hg⟩ := hP y hy
  rw [hg]
  refine (abs_add_le ..).trans (le_trans ?_
    (Finset.single_le_sum (f := fun j : ℝ × ℝ => |j.1| + |j.2| * |H|)
      (fun _ _ => by positivity) hi))
  rw [abs_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (by
    rw [abs_of_pos hy.1,abs_of_pos (hy.1.trans hy.2)]
    exact hy.2.le) (abs_nonneg _))

theorem Profile.avoid {g : ℝ → ℝ} (h : Profile H g) (z : ℂ) :
    ∀ᵐ a ∂orientation, ∀ i : Sweep.Site, i ≠ 0 →
      let w := z + rotation a (embed i)
      w.im ∈ Ioo 0 H → w.re ≠ g w.im := by
  obtain ⟨P,hP⟩ := h.2
  have hv : ∀ᵐ a ∂orientation, ∀ j : ↥P, ∀ i : Sweep.Site, i ≠ 0 →
      1 * (z + rotation a (embed i)).re + (-j.val.2) * (z + rotation a (embed i)).im ≠ j.val.1 :=
    ae_all_iff.mpr fun j => ae_avoid_line z 1 (-j.val.2) j.val.1 (.inl one_ne_zero)
  filter_upwards [hv] with a ha i hi w hw he
  obtain ⟨j,hj,hg⟩ := hP w.im hw
  apply ha ⟨j,hj⟩ i hi
  change 1 * w.re + (-j.2) * w.im = j.1
  rw [he,hg,one_mul,neg_mul,← sub_eq_add_neg,add_sub_cancel_right]

namespace Path

theorem window (h : Path H p q f mark) : Sweep.Window (region H p q f) := by
  obtain ⟨L,hL⟩ := h.last.bound
  obtain ⟨R,hR⟩ := h.first.bound
  refine ⟨h.measurable_region,isBounded_iff_forall_norm_le.mpr ⟨max L R + H,?_⟩⟩
  intro z hz
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  refine add_le_add (abs_le.mpr ⟨?_,?_⟩) (by rw [abs_of_pos hz.1.1]; exact hz.1.2.le)
  · exact (neg_le_neg (le_max_left _ _)).trans ((abs_le.mp (hL _ hz.1)).1.trans hz.2.1.le)
  exact hz.2.2.trans ((le_abs_self _).trans ((hR _ hz.1).trans (le_max_right _ _)))

theorem untied (h : Path H p q f mark) : Untied (region H p q f) mark := by
  filter_upwards [ae_restrict_mem h.measurable_region] with z hz
  filter_upwards [(h.profile _ (h.inverse z hz).1).avoid z] with a ha i hi hw he
  exact ha i hi hw.1 (by rw [← he]; exact (h.inverse _ hw).2.symm)

end Path

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Incidence
end
