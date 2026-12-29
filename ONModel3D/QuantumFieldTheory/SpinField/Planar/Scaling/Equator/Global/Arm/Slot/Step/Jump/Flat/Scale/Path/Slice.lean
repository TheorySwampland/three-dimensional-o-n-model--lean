module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Scale.Path.Bend
import Mathlib.Tactic.Linarith

/-! The polar clock on the truncated front is the actual angle of the point.
The outgoing part of a bent graph cannot meet the open first-arm disk. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Scale.Path

open MeasureTheory Set Real
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Incidence (Profile region)

variable {H p q t u y b N l : ℝ}

variable {f : ℝ → ℝ → ℝ} {L : ℝ}

def slice (H p q L : ℝ) (f : ℝ → ℝ → ℝ) := region H p q f ∩ {z | ‖z‖ < L}

structure Radial (H p q L : ℝ) (f : ℝ → ℝ → ℝ) : Prop extends Motion H p q f where
  start : 0 < p
  stop : q ≤ π/2
  line : ∀ t ∈ Icc p q, ∀ y ∈ Ioo 0 H, y ≤ L*sin t → f t y = straight t y
  lower : ∀ t ∈ Icc p q, ∀ y ∈ Ioo 0 H, straight t y ≤ f t y

namespace Radial

variable (h : Radial H p q L f)
include h

theorem angles (ht : t ∈ Icc p q) : t ∈ Ioo (0:ℝ) π :=
  ⟨h.start.trans_le ht.1,ht.2.trans_lt (h.stop.trans_lt (half_lt_self pi_pos))⟩

theorem clock_forward (hl : 0 < l) (hlL : l < L) (ht : t ∈ Ico p q) (hy : l*sin t < H) :
    ray t l ∈ region H p q f ∧ clock H p q f (ray t l) = t := by
  have ht' := Ico_subset_Icc_self ht
  have hs := sin_pos_of_pos_of_lt_pi (h.angles ht').1 (h.angles ht').2
  have hx : (ray t l).im ∈ Ioo 0 H := ⟨mul_pos hl hs,hy⟩
  have he : f t (ray t l).im = (ray t l).re :=
    (h.line t ht' _ hx (mul_le_mul_of_nonneg_right hlL.le hs.le)).trans
      (straight_front (h.angles ht') _)
  have hr := (h.toMotion.region_iff hx ht' he).mpr ht.2
  exact ⟨hr,h.toMotion.clock_eq hr ht' he⟩

theorem clock_backward (hl : 0 < l) (ht : t ∈ Ioo (-π) π) (hz : ray t l ∈ slice H p q L f) :
    t ∈ Ico p q ∧ clock H p q f (ray t l) = t := by
  let u := clock H p q f (ray t l)
  obtain ⟨hu,he⟩ := h.toMotion.hit hz.1
  have hy : 0 < l*sin t := hz.1.1.1
  have ht₀ : 0 < t := by
    by_contra! ht₀
    have hs := sin_nonneg_of_nonneg_of_le_pi (neg_nonneg.mpr ht₀)
      (show -t ≤ π by linarith only [ht.1])
    rw [sin_neg] at hs
    exact hy.not_ge (mul_nonpos_of_nonneg_of_nonpos hl.le (neg_nonneg.mp hs))
  have hus : u ∈ Icc p q := hu
  have hp := h.angles hus
  have ha : t ≤ u := by
    by_contra! htu
    have hg := straight_strict hp.1 ht.2 hy
      (left_mem_Icc.mpr htu.le) (right_mem_Icc.mpr htu.le) htu
    have hh := (h.lower u hu _ hz.1.1).trans_eq he
    rw [ray_im,←straight_front ⟨ht₀,ht.2⟩ l,ray_im] at hh
    exact hg.not_ge hh
  have hs := strictMonoOn_sin.monotoneOn
    (show t ∈ Icc (-(π/2)) (π/2) from
      ⟨by linarith only [ht₀,pi_pos],ha.trans (hus.2.trans h.stop)⟩)
    (show u ∈ Icc (-(π/2)) (π/2) from
      ⟨by linarith only [hp.1,pi_pos],hus.2.trans h.stop⟩) ha
  have hsize : l < L := (ray_norm t hl.le).symm.trans_lt hz.2
  have hw : (ray t l).im ≤ L*sin u := mul_le_mul hsize.le hs
    (sin_pos_of_pos_of_lt_pi ht₀ ht.2).le (hl.trans hsize).le
  have hc := (h.line u hu _ hz.1.1 hw).symm.trans he
  have heq : u = t := by
    have hk := straight_strict ht₀ hp.2 hy
    exact hk.injOn (right_mem_Icc.mpr ha) (left_mem_Icc.mpr ha)
      (hc.trans (straight_front ⟨ht₀,ht.2⟩ l).symm)
  exact ⟨⟨heq ▸ hus.1,heq ▸ (h.toMotion.region_iff hz.1.1 hus he).mp hz.1⟩,heq⟩

theorem slice_iff (hl : 0 < l) (ht : t ∈ Ioo (-π) π) :
    ray t l ∈ slice H p q L f ↔ t ∈ Ico p q ∧ l < min L (H/sin t) := by
  constructor
  · intro hz
    have htu := (h.clock_backward hl ht hz).1
    obtain ⟨ht₀,hπ⟩ := h.angles (Ico_subset_Icc_self htu)
    exact ⟨htu,lt_min ((ray_norm _ hl.le).symm.trans_lt hz.2)
      ((lt_div_iff₀ (sin_pos_of_pos_of_lt_pi ht₀ hπ)).mpr hz.1.1.2)⟩
  rintro ⟨htu,hu⟩
  have he := lt_min_iff.mp hu
  obtain ⟨ht₀,hπ⟩ := h.angles (Ico_subset_Icc_self htu)
  exact ⟨(h.clock_forward hl he.1 htu
    ((lt_div_iff₀ (sin_pos_of_pos_of_lt_pi ht₀ hπ)).mp he.2)).1,
    (ray_norm _ hl.le).trans_lt he.1⟩

end Radial

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Scale.Path
end
