module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Local
public import UniqueCFT.Entropy.Inner.Polygon.LongWing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A thin rectangular wing at positive distance

Two adjacent secants compare the conditional information
of the thin wing to that of a wing of macroscopic length. The
middle rectangle already contains a disk. This gives a bound
uniform in the length of the other wing. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Depth

open MeasureTheory Set Filter
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep

variable {S : Finset Sweep.Site → ℝ} {b r v w l ε : ℝ} {z : ℂ}

open Buffer

variable {d : Side} {p : Pole} {c C D : ℝ}

variable {R t u q L : ℝ} {F : Frame}

open Inner.Polygon (stripWing stripWing_disk)

theorem transpose (ht : TranslationInvariant S) (w l : ℝ) :
    stripCost S w l = stripCost S l w := by
  let i : Circle := ⟨Complex.I, by
    change Complex.I ∈ Metric.sphere (0:ℂ) 1
    rw [Metric.mem_sphere,dist_zero_right,Complex.norm_I]⟩
  apply average_rigid ht (window_strip _ _ _) (window_strip _ _ _)
    (Complex.mk (w/2) (-(l/2))) i
  intro z
  simp only [mem_strip,rotation_apply,show (i:ℂ) = Complex.I from rfl,Complex.add_im,
    Complex.add_re,Complex.I_mul_re,Complex.I_mul_im,abs_lt]
  constructor <;> rintro ⟨⟨h₁,h₂⟩,h₃,h₄⟩ <;>
    refine ⟨⟨?_,?_⟩,?_,?_⟩ <;> linarith only [h₁,h₂,h₃,h₄]

theorem concave (hs : StripEntropy S b) (q : ℝ) :
    ConcaveOn ℝ (Ioi 0) (stripCost S q) := by
  rw [show stripCost S q = fun x => stripCost S x q from funext (transpose hs.translate q)]
  exact stripCost_concave_width hs.submod hs.translate hs.nonneg q

theorem secant {f : ℝ → ℝ} (hc : ConcaveOn ℝ (Ioi 0) f) (hl : 0 < l)
    (hu : 0 < u) (hv : 0 < v) :
    (f (l+u+v)-f (l+u)) * u ≤ (f (l+u)-f l) * v := by
  have hm := lt_add_of_pos_right l hu
  have hn := lt_add_of_pos_right (l+u) hv
  have h : _root_.slope f (l+u+v) (l+u) ≤ _root_.slope f (l+u+v) l :=
    hc.antitoneOn_slope_lt (hl.trans (hm.trans hn)) ⟨hl,hm.trans hn⟩ ⟨hl.trans hm,hn⟩ hm.le
  rw [slope_comm f (l+u+v) (l+u),slope_comm f (l+u+v) l] at h
  have he := h.trans (hc.antitoneOn_slope_gt hl
    ⟨hl.trans hm,hm⟩ ⟨hl.trans (hm.trans hn),hm.trans hn⟩ hn.le)
  rw [slope_def_field,slope_def_field,add_sub_cancel_left,add_sub_cancel_left] at he
  exact (div_le_div_iff₀ hv hu).mp he

theorem wing (hs : StripEntropy S b) (hR : 0 < R) (hq : 0 < q)
    (hl : 2*q ≤ l-R) (hl' : l ≤ 9*q) (hu : 0 < u) (hv : 0 ≤ v) :
    stripWing S q l u v ≤ (u/R) * excess S q (8*q) := by
  have h₁ := secant (concave hs (2*q)) (by linarith only [hq,hl] : 0 < l-R) hR hu
  rw [sub_add_cancel] at h₁
  have h₂ := secant (concave hs (2*q)) (by linarith only [hq,hl,hR,hv] : 0 < l+v) hu hR
  have h₃ := stripWing_disk hs.submod hs.translate hs.nonneg hq hl hR.le
    (show 0 ≤ R+v+u by positivity) (by linarith only [hl'])
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h₃ (div_nonneg hu.le hR.le))
  rw [div_mul_eq_mul_div,le_div_iff₀ hR]
  unfold stripWing
  rw [sub_add_cancel,show l-R+(R+v+u) = l+v+u by ring,
    show l+(R+v+u) = l+v+u+R by ring,show l+u+v = l+v+u by ring]
  linarith only [h₁,h₂]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Depth
end
