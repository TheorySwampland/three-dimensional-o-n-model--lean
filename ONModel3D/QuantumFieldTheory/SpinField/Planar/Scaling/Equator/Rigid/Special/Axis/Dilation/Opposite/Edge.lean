module

public import UniqueCFT.Analysis.Modular.Logarithm.Strip
public import UniqueCFT.Conformal.Domain.Tube
import Mathlib.Analysis.Complex.PhragmenLindelof
import Mathlib.Tactic.Linarith

/-! A future translation continued to the upper half-plane, followed by a
modular group at a complex time which depends on the translation. The
modular time is real where the translated vector may leave the graph, so
the maximum principle gives a norm bound at every interior point. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Dilation.Opposite

open UniqueCFT.Modular UniqueCFT.Modular.Inclusion UniqueCFT.Modular.Logarithm
open UniqueCFT.Modular.Borchers (strip orbit_add)
open UniqueCFT.Diamond.Domain Complex Filter Set
open scoped Real Topology

section Half

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {F : ℂ → E} {A B : ℝ}

/-- A bounded function on the upper half-plane is bounded by its boundary values. -/
theorem half_bound (hd : DifferentiableOn ℂ F {w : ℂ | 0 < w.im})
    (hc : ContinuousOn F {w : ℂ | 0 ≤ w.im}) (hb : ∀ w : ℂ, 0 ≤ w.im → ‖F w‖ ≤ A)
    (hr : ∀ t : ℝ, ‖F t‖ ≤ B) {z : ℂ} (hz : 0 ≤ z.im) : ‖F z‖ ≤ B := by
  let f (w : ℂ) := F (I * w)
  have hi (w : ℂ) : (I * w).im = w.re := by simp
  have hcl : closure {w : ℂ | 0 < w.re} = {w : ℂ | 0 ≤ w.re} := closure_setOfPred_lt_re 0
  have hm : Differentiable ℂ (fun w : ℂ => I * w) := by fun_prop
  have hf : DiffContOnCl ℂ f {w | 0 < w.re} := by
    refine ⟨hd.comp hm.differentiableOn fun w hw => ?_, ?_⟩
    · change 0 < (I * w).im
      rwa [hi]
    · rw [hcl]
      refine hc.comp hm.continuous.continuousOn fun w hw => ?_
      change 0 ≤ (I * w).im
      rwa [hi]
  have he := PhragmenLindelof.right_half_plane_of_bounded_on_real (C := B) (z := -I * z) hf
    ⟨0, zero_lt_two, 0, Asymptotics.IsBigO.of_bound A ?_⟩ ?_ (fun x => ?_) (by simpa using hz)
  · simpa only [f, ← mul_assoc, mul_neg, I_mul_I, neg_neg, one_mul] using he
  · filter_upwards [mem_inf_of_right (mem_principal_self _)] with w hw
    rw [zero_mul, Real.exp_zero, norm_one, mul_one]
    exact hb _ (by rw [hi]; exact le_of_lt hw)
  · refine ⟨A, eventually_map.mpr ?_⟩
    filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx
    exact hb _ (by rw [hi]; exact hx)
  · have h : I * (x * I) = ((-x : ℝ) : ℂ) := by
      rw [mul_left_comm, I_mul_I]
      push_cast
      ring
    change ‖F (I * (x * I))‖ ≤ B
    rw [h]
    exact hr _

end Half

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {S : StandardSubspace E} {x : E} {B s : ℝ}

/-- The estimate at an interior point of the upper half-plane. -/
theorem edge (A : TubeAxis E) {χ : ℂ → ℂ} (hd : DifferentiableOn ℂ χ {w : ℂ | 0 < w.im})
    (hc : ContinuousOn χ {w : ℂ | 0 ≤ w.im}) (hs : ∀ w : ℂ, 0 ≤ w.im → χ w ∈ strip)
    (hx : ‖x‖ ≤ B)
    (hr : ∀ t : ℝ, (χ t).im = 0 ∨ ∃ y, Graph S (A.act t x) y ∧ ‖y‖ ≤ B)
    {z : ℂ} (hz : 0 ≤ z.im) (n : ℕ) : ‖smooth S n (χ z) (A.act z x)‖ ≤ B := by
  obtain ⟨C, hC, hb⟩ := smooth_bound S n
  refine half_bound (F := fun z => smooth S n (χ z) (A.act z x)) (A := C * ‖x‖)
    (((smooth_differentiable S n).comp_differentiableOn hd).clm_apply (A.upper x).hol)
    (((smooth_differentiable S n).continuous.comp_continuousOn hc).clm_apply (A.upper x).cont)
    (fun w hw => ((smooth S n _).le_of_opNorm_le (hb _ (hs w hw)) _).trans
      (mul_le_mul_of_nonneg_left (A.contract hw x) hC)) (fun t => ?_) hz
  have ht : (0:ℝ) ≤ (t : ℂ).im := by simp
  have ha : ‖A.act t x‖ ≤ B := (A.contract ht x).trans hx
  rcases hr t with h | ⟨y, hg, hy⟩
  · have he : χ t = ((χ t).re : ℂ) := Complex.ext rfl (by simpa using h)
    rw [he, smooth_real, (motion S _).norm_map]
    exact (low_contract S n _).trans ha
  · exact (smooth_le hg n (hs t ht)).trans (max_le ha hy)

theorem smooth_shift (S : StandardSubspace E) (n : ℕ) (z : ℂ) (t : ℝ) (x : E) :
    smooth S n (z + t) x = motion S t (smooth S n z x) := orbit_add S t z _

theorem smooth_norm (S : StandardSubspace E) (n : ℕ) (z : ℂ) (x : E) :
    ‖smooth S n z x‖ = ‖smooth S n (z.im * I) x‖ := by
  have h := smooth_shift S n (z.im * I) z.re x
  rw [add_comm, re_add_im] at h
  rw [h, (motion S _).norm_map]

/-- The bound at one imaginary time holds at all smaller times. -/
theorem lower (hx : ‖x‖ ≤ B) {n : ℕ} (hs : ‖smooth S n (s * I) x‖ ≤ B) (hs' : s ≤ π)
    {z : ℂ} (hz : 0 ≤ z.im) (hz' : z.im ≤ s) : ‖smooth S n z x‖ ≤ B := by
  rcases (hz.trans hz').eq_or_lt with h | h
  · have hi : z.im = 0 := le_antisymm (hz'.trans h.ge) hz
    rwa [smooth_norm, hi, h]
  obtain ⟨C, hC, hb⟩ := smooth_bound S n
  refine PhragmenLindelof.horizontal_strip (a := 0) (b := s) (f := fun w => smooth S n w x)
    ((smooth_differentiable S n).clm_apply (differentiable_const x)).diffContOnCl
    ⟨0, by rw [sub_zero]; positivity, 0, Asymptotics.IsBigO.of_bound (C * ‖x‖) ?_⟩
    (fun w hw => ?_) (fun w hw => ?_) hz hz'
  · filter_upwards [mem_inf_of_right (mem_principal_self _)] with w hw
    rw [zero_mul, Real.exp_zero, norm_one, mul_one]
    exact (smooth S n w).le_of_opNorm_le (hb w ⟨hw.1.le, hw.2.le.trans hs'⟩) x
  · rw [smooth_norm, hw, ofReal_zero, zero_mul, ← ofReal_zero, smooth_real, motion_zero]
    exact (low_contract S n x).trans hx
  · rwa [smooth_norm, hw]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Dilation.Opposite
end
