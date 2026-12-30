module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Biarc.Quadratic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Removing a line from a bounded open patch. Use a small rotation
depending on the patch to avoid the omitted point of the chart. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Biarc

open Set Real
open Refined.Latitude (center)
open Refined.Cell (Seam)
open Corner (Rotations)
open UniqueCFT.Entropy.Sweep (direction norm_mul_direction)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Modular.Inclusion (Ground)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {ξ : ℝ → H}

local notation "M" => planeNet G.net

theorem line_re (hM : Seamless M) (hr : Rotations G ξ) (a : ℝ) :
    Seam M {z : ℂ | z.re = a} := by
  have hc : IsClosed {z : ℂ | z.re = a} := isClosed_eq Complex.continuous_re continuous_const
  refine ⟨hc,?_⟩
  intro A ho hb
  obtain ⟨R,hR⟩ := isBounded_iff_forall_norm_le.mp hb.closure
  let q := 1/(|a|+|R|+1)
  have hp : 0 < q := by unfold q; positivity
  have hq : q*R < 2 := by
    rw [show q = 1/(|a|+|R|+1) from rfl,div_mul_eq_mul_div,div_lt_iff₀ (by positivity)]
    linarith only [le_abs_self R,abs_nonneg a,abs_nonneg R]
  have ha : a*q < 2 := by
    rw [mul_comm,show q = 1/(|a|+|R|+1) from rfl,div_mul_eq_mul_div,div_lt_iff₀ (by positivity)]
    linarith only [le_abs_self a,abs_nonneg a,abs_nonneg R]
  have hd (z : ℂ) (hz : z ∈ closure A) : 2-q*z ≠ 0 := by
    intro he
    have he' := congrArg norm (sub_eq_zero.mp he)
    rw [Complex.norm_ofNat,norm_mul,Complex.norm_real,Real.norm_of_nonneg hp.le] at he'
    exact hq.not_ge (he'.trans_le (mul_le_mul_of_nonneg_left (hR z hz) hp.le))
  obtain ⟨U,-,-,hu⟩ := center_action hr q
  exact remove_image hM (center_open ho fun z hz => hd z (subset_closure hz))
    (center_bounded hb hd) (hu _ ho hb hd)
    (hu _ (ho.sdiff hc) (hb.subset sdiff_subset) fun z hz => hd z (closure_mono sdiff_subset hz))
    (fun z hz he => center_line (hd z (subset_closure hz)) he)
    (quadratic_seam hM (mul_ne_zero hp.ne' (sub_pos.mpr ha).ne') _ _ _)

theorem line (hM : Seamless M) (hr : Rotations G ξ) {b c : ℝ} (h : b ≠ 0 ∨ c ≠ 0) (a : ℝ) :
    Seam M {z : ℂ | b*z.re+c*z.im = a} := by
  let v : ℂ := ⟨b,-c⟩
  have hv : v ≠ 0 := by
    intro he
    rcases h with h|h
    · exact h (congrArg Complex.re he)
    have hi : -c = 0 := congrArg Complex.im he
    exact h (neg_eq_zero.mp hi)
  let u := direction v
  have hc : IsClosed {z : ℂ | b*z.re+c*z.im = a} := isClosed_eq (by fun_prop) continuous_const
  refine ⟨hc,?_⟩
  intro A ho hb
  obtain ⟨U,-,-,hu⟩ := axial_action hr u
  have hi : IsOpen ((fun z => (u:ℂ)*z) '' A) := (rotation u).toHomeomorph.isOpenMap _ ho
  have hb' : Bornology.IsBounded ((fun z => (u:ℂ)*z) '' A) :=
    (hb.isCompact_closure.image (continuous_const.mul continuous_id)).isBounded.subset
      (image_mono subset_closure)
  refine remove_image hM hi hb' (hu _ ho hb) (hu _ (ho.sdiff hc) (hb.subset sdiff_subset))
    (fun z _ hz => ?_) (line_re hM hr (a/‖v‖))
  change ((u:ℂ)*z).re = a/‖v‖
  rw [eq_div_iff (norm_ne_zero_iff.mpr hv),mul_comm,← Complex.re_ofReal_mul,← mul_assoc,
    show (‖v‖:ℂ)*u = v from norm_mul_direction v,Complex.mul_re]
  change b*z.re-(-c)*z.im = a
  rw [neg_mul,sub_neg_eq_add]
  exact hz

theorem line_im (hM : Seamless M) (hr : Rotations G ξ) (a : ℝ) :
    Seam M {z : ℂ | z.im = a} := by
  simpa only [zero_mul,one_mul,zero_add] using line hM hr
    (Or.inr one_ne_zero : (0:ℝ) ≠ 0 ∨ (1:ℝ) ≠ 0) a

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Biarc
end
