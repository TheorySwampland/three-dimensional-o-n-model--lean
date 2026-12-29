module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Shoulder.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Rim.Rate.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Cap.Line
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Rotate a small patch at an affine shoulder, keeping the test fixed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Shoulder

open MeasureTheory Set Filter
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Arm Arm.Slot.Step.Jump Rim.Move

open Flat (room window_room)
variable {S : Finset Sweep.Site → ℝ} {A X : Set ℂ} {f : ℝ → ℝ}
    {x p R d α : ℝ}

private theorem chart (x y p : ℝ) :
    ∃ q : ℂ → ℂ, Front.Rigid q ∧ Continuous q ∧
    (∀ z, ‖q z - ⟨x,y⟩‖ = ‖z‖) ∧
    (∀ z, z.im < 0 ↔ (q z).im < y+p*((q z).re-x)) ∧
    (∀ z, z.im ≤ 0 ↔ (q z).im ≤ y+p*((q z).re-x)) := by
  let l : Flat.Cap.Line := ⟨x,y,p⟩
  obtain ⟨v,a,ha⟩ := l.rigid
  let c : ℂ := ⟨x,y⟩
  let q (z : ℂ) := c + rotation a⁻¹ z
  have hc : l.place c = 0 := by
    apply Complex.ext <;> simp [Flat.Cap.Line.place,Flat.Cap.Line.along,Flat.Cap.Line.normal,
      Flat.Cap.Line.height,l,c]
  have he (z : ℂ) : l.place (q z) = z := by
    rw [ha,show q z = c + rotation a⁻¹ z by rfl,map_add,← add_assoc,← ha,hc,zero_add]
    simp only [rotation_apply,← mul_assoc,← Circle.coe_mul,mul_inv_cancel]
    simp
  have hl : 0 < 1+l.slope^2 := by positivity
  have h (z : ℂ) : z.im = ((q z).im - l.height (q z).re) / (1+l.slope^2) * l.stretch :=
    congrArg Complex.im (he z).symm
  refine ⟨q,⟨c,a⁻¹,fun _ => rfl⟩,continuous_const.add (rotation a⁻¹).continuous,
    fun z => by simp [q,c],fun z => ?_,fun z => ?_⟩
  · rw [h,← zero_mul l.stretch,mul_lt_mul_iff_left₀ l.stretch_pos,div_lt_iff₀ hl,
      zero_mul,sub_lt_zero]
    rfl
  rw [h,← zero_mul l.stretch,mul_le_mul_iff_left₀ l.stretch_pos,div_le_iff₀ hl,
    zero_mul,sub_nonpos]
  rfl

private theorem straight (hs : Submodular S) (he : ExteriorMonotone S)
    (ht : TranslationInvariant S) (hR : 0 < R) (hd : 2*d ≤ R/2/8)
    (h : ∀ t ∈ Icc (-R) R, f (x+t) = f x + p*t)
    (ha : Cut f A) (hx : Sweep.Window X) (hi : X ⊆ box ⟨x,f x⟩ d d) :
    fee S (box ⟨x,f x⟩ R R) X A ≤ 2 * Rim.G S (R/2) ((1/8)*(R/2)) (2*d) := by
  obtain ⟨q,hr,hc,hn,hl,hu⟩ := chart x (f x) p
  let B := (q ⁻¹' A) ∩ {z : ℂ | z.im ≠ 0}
  have hb : MeasurableSet B :=
    (ha.measurable.preimage hc.measurable).inter
      ((isClosed_eq Complex.continuous_im continuous_const).measurableSet.compl)
  have hh (z : ℂ) (hz : z ∈ room (R/2) (R/2)) : q z ∈ box ⟨x,f x⟩ R R := by
    have hm : ‖q z - ⟨x,f x⟩‖ < R := by
      rw [hn]
      exact (Complex.norm_le_abs_re_add_abs_im z).trans_lt (by linarith only [hz.1,hz.2])
    exact ⟨(Complex.abs_re_le_norm _).trans_lt hm,(Complex.abs_im_le_norm _).trans_lt hm⟩
  have e : fee S (q ⁻¹' box ⟨x,f x⟩ R R) (q ⁻¹' X) B = fee S (box ⟨x,f x⟩ R R) X A := by
    refine fee_congr ht hr (preimage_window hr (window_box ..)) (window_box ..)
      (preimage_window hr hx) hx hb ha.measurable (.of_forall fun _ => Iff.rfl)
      (.of_forall fun _ => Iff.rfl) ?_
    filter_upwards [Front.avoid_im 0] with z hz
    exact fun _ => and_iff_left hz
  rw [← e]
  refine pair_bound hs he ht (preimage_window hr (window_box ..)) (preimage_window hr hx)
    hb (by linarith only [hR]) (by linarith only [hR,hd]) (fun z hz => hh z hz) ?_ ?_
  · intro z hz
    have hz' := hi (show q z ∈ X from hz)
    have hm : ‖z‖ < 2*d := by
      rw [← hn]
      refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
      rw [Complex.sub_re,Complex.sub_im,two_mul]
      exact add_lt_add hz'.1 hz'.2
    simp only [box,mem_ofPred_eq,Complex.zero_re,Complex.zero_im,sub_zero]
    exact ⟨(Complex.abs_re_le_norm z).trans_lt (by linarith only [hm,hd]),
      (Complex.abs_im_le_norm z).trans_lt hm⟩
  intro z hz _
  have hu' : |(q z).re-x| < R := (hh z hz).1
  have hf := h ((q z).re-x) (abs_le.mp hu'.le)
  rw [add_sub_cancel] at hf
  constructor
  · intro h0
    exact ⟨ha.below _ (((hl z).mp h0).trans_eq hf.symm),ne_of_lt h0⟩
  rintro ⟨hz',hne⟩
  exact lt_of_le_of_ne ((hu z).mpr ((ha.above _ hz').trans_eq hf)) hne

theorem affine (hs : Submodular S) (he : ExteriorMonotone S) (ht : TranslationInvariant S)
    (hp : Rim.Rate.Power (Rim.G S) (1/8) α) : Tip S .affine α := by
  obtain ⟨δ,C,hδ,hC,h⟩ := hp
  intro K τ _ hτ
  have ht' := hτ.1
  refine ⟨min (τ/64) (δ*τ/8),2*C*(8/τ)^α,by positivity,by positivity,?_⟩
  rintro x L ε f A X hL ⟨hε,he'⟩ ⟨p,_,hf⟩ ha hx hi
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp he'
  have hv := mul_le_mul_of_nonneg_right h₁ hL.le
  have hw := mul_le_mul_of_nonneg_right h₂ hL.le
  refine (straight hs he ht (mul_pos ht' hL) (by linarith only [hv]) hf ha hx hi).trans ?_
  refine (mul_le_mul_of_nonneg_left (h _ _ (by positivity) (by positivity)
    (by linarith only [hw])) zero_le_two).trans_eq ?_
  rw [show 2*(2*ε*L)/(τ*L/2) = 8/τ*ε by field_simp; ring,
    Real.mul_rpow (by positivity) hε.le]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Shoulder
end
