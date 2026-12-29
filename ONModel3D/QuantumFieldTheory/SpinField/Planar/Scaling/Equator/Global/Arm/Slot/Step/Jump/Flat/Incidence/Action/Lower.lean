module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Incidence.Action.Definition
import Mathlib.Tactic.Linarith

/-! The affine lower front moves with the horizontal displacement
as its clock. Its conditioning region is exactly the current chamber. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Incidence

open MeasureTheory Set Filter Real
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open TwoSided

variable {S : Finset Sweep.Site → ℝ} {b T H m A B p q : ℝ}
    {f : ℝ → ℝ → ℝ} {mark : ℂ → ℝ} {z : ℂ}

namespace Advance

def band (T m A B : ℝ) := {z : ℂ | z.im ∈ Ioo (-T) 0 ∧ -B - m*z.im < z.re ∧
  z.re ≤ -A - m*z.im}

def time (m : ℝ) (z : ℂ) := -m*z.im - z.re

theorem measurable_time (m : ℝ) : Measurable (time m) :=
  (measurable_const.mul Complex.measurable_im).sub Complex.measurable_re

theorem window_band (T m A B : ℝ) : Sweep.Window (band T m A B) := by
  have hm := Complex.measurable_im
  refine ⟨(hm measurableSet_Ioo).inter ((measurableSet_lt (measurable_const.sub
    (measurable_const.mul hm)) Complex.measurable_re).inter
    (measurableSet_le Complex.measurable_re (measurable_const.sub (measurable_const.mul hm)))),?_⟩
  refine isBounded_iff_forall_norm_le.mpr ⟨max |A| |B| + |m| * T + T,?_⟩
  intro z hz
  have hy : |z.im| ≤ T := by rw [abs_of_neg hz.1.2]; linarith only [hz.1.1]
  have hm' := (abs_mul m z.im).le.trans (mul_le_mul_of_nonneg_left hy (abs_nonneg m))
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  refine add_le_add (abs_le.mpr ⟨?_,?_⟩) hy
  · linarith only [hz.2.1,le_abs_self B,le_max_right |A| |B|,le_abs_self (m*z.im),hm']
  linarith only [hz.2.2,neg_le_abs A,le_max_left |A| |B|,neg_le_abs (m*z.im),hm']

theorem untied (T m A B : ℝ) : Untied (band T m A B) (time m) := by
  filter_upwards with z
  filter_upwards [ae_avoid_line z 1 m (-time m z) (.inl one_ne_zero)] with a ha i hi _ he
  apply ha i hi
  rw [← he,time,neg_sub,one_mul,neg_mul,sub_neg_eq_add]

variable {g : ℝ → ℝ}

theorem union_band (hAB : A ≤ B) (T H m : ℝ) (g : ℝ → ℝ) :
    J T H m A g ∪ band T m A B = J T H m B g := by
  ext z
  simp only [J,D,band,mem_union,mem_ofPred_eq,mem_Ioo]
  grind

theorem disjoint (T H m A B : ℝ) (g : ℝ → ℝ) : Disjoint (band T m A B) (J T H m A g) := by
  apply disjoint_left.mpr
  intro z hz h
  rcases h with h | h
  · exact hz.2.2.not_gt h.2.2
  exact hz.1.2.not_ge h.1.le

theorem past (hz : z ∈ band T m A B) (H : ℝ) (g : ℝ → ℝ) :
    history (band T m A B) (J T H m A g) (time m) z = J T H m (time m z) g := by
  ext w
  simp only [history,J,D,band,time,mem_union,mem_ofPred_eq,mem_Ioo] at *
  grind

theorem lower_limit (hs : StripEntropy S b) (hT : 0 < T) (hH : 0 < H)
    (hAB : A ≤ B) (hg : Measurable g) (m : ℝ) :
    Tendsto (fun n => average S (J T H m B g ∩ Flux.exhaust (T+H) n) -
      average S (J T H m A g ∩ Flux.exhaust (T+H) n)) atTop
      (𝓝 (∫ z in band T m A B, inside S (J T H m (time m z) g) z)) := by
  have hx : J T H m A g ∪ band T m A B ⊆ Flux.window (T+H) := by
    rw [union_band hAB]
    intro z hz
    change |z.im| < T + H
    rcases hz with hz | hz
    · exact abs_lt.mpr ⟨by linarith only [hz.1,hH],by linarith only [hz.2.1,hH,hT]⟩
    exact abs_lt.mpr ⟨by linarith only [hz.1,hT,hH],by linarith only [hz.2.1,hT]⟩
  have hl := Flux.tendsto_sweep hs.submod hs.translate hs.site (window_band ..)
    (measurable_J T H m A hg) (disjoint ..) (measurable_time m) (untied ..) hx
  rw [union_band hAB] at hl
  have hi : (∫ z in band T m A B, inside S (J T H m (time m z) g) z) =
      ∫ z in band T m A B, inside S (history (band T m A B) (J T H m A g) (time m) z) z := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (window_band T m A B).measurable] with z hz
    rw [past hz]
  rw [hi]
  exact hl

end Advance

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Incidence
end
