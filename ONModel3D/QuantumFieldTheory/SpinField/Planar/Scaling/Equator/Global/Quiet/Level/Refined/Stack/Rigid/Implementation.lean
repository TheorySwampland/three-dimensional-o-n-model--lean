module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Stack.Rigid.Factor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! If the transported north pole is south, first rotate the
original bounded set through a small nonzero meridian angle.
This removes the exceptional orientation without changing the
requested domain or losing any part of a measured region. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Stack.Rigid

open Set Metric Real Biarc
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Geometry.Wedge (Motion conjugate)
open UniqueCFT.Entropy.Pulse (planeNet)
open scoped ComplexConjugate RealInnerProductSpace


open Refined.Latitude (center)

variable {Q : Space → Space} {A : Set ℂ} {q : ℝ}

theorem regular_chart (h : Preserves Q) (hn : -1 < Q north 0)
    (ha : Bornology.IsBounded A) (hr : Regular Q A) : Realizes Q A := by
  obtain ⟨u,q,hq⟩ := align ((h north north).trans (north_inner north)) hn
  let S := (Turn.tilt (-q)).act ∘ (Turn.axial u⁻¹).act ∘ Q
  have hs : Preserves S := Preserves.comp (Turn.tilt (-q)).inner
    (Preserves.comp (Turn.axial u⁻¹).inner h)
  have he : S north = north := by
    have hi (y) : (Turn.axial u⁻¹).act ((Turn.axial u).act y) = y := by
      simpa only [inv_inv] using Turn.unturn u⁻¹ y
    simp only [S,Function.comp_apply,hq,hi]
    simpa only [neg_neg] using Turn.untilt (-q) north
  have hm : Q = (Turn.axial u).act ∘ (Turn.tilt q).act ∘ S := by
    funext y
    simp only [S,Function.comp_apply,Turn.untilt,Turn.unturn]
  obtain ⟨f,hf⟩ := polar hs he ha
  have hp : Regular (Turn.tilt q).act (f '' A) := by
    obtain ⟨ε,hε,hv⟩ := hr
    refine ⟨ε,hε,?_⟩
    rintro _ ⟨z,hz,rfl⟩
    rw [hf.point z hz]
    have h₀ := hv z hz
    rw [congrFun hm (stereo z)] at h₀
    exact h₀
  have hc := tilt hf.bounded (no_pole hp)
  rw [hm]
  exact ⟨_,hf.comp (hc.comp (axial hc.bounded u))⟩

theorem small_turn (ha : Bornology.IsBounded A) :
    ∃ q : ℝ, 0 < q ∧ Chart (Turn.tilt q).act A (center q) := by
  obtain ⟨R,hR⟩ := isBounded_iff_forall_norm_le.mp ha.closure
  let q := 1/(|R|+1)
  have hq : 0 < q := by unfold q; positivity
  refine ⟨q,hq,tilt ha ?_⟩
  intro z hz hn
  have hu := congrArg norm (sub_eq_zero.mp hn)
  rw [Complex.norm_ofNat,norm_mul,Complex.norm_real,Real.norm_of_nonneg hq.le] at hu
  have he : q*(|R|+1) = 1 := one_div_mul_cancel (by positivity)
  linarith only [hu,mul_le_mul_of_nonneg_left ((hR z hz).trans (le_abs_self R)) hq.le,he,hq]

theorem exceptional (h : Preserves Q) (hn : ¬ -1 < Q north 0) (hq : 0 < q) :
    -1 < Q ((Turn.tilt (-q)).act north) 0 := by
  have he := h north north
  rw [north_inner,dot,Matrix.vec3_dotProduct] at he
  change Q north 0 * Q north 0 + Q north 1 * Q north 1 + Q north 2 * Q north 2 = 1 at he
  have hh : Q north 0 = -1 := by nlinarith only [he,hn,sq_nonneg (Q north 1),sq_nonneg (Q north 2)]
  have hy : Q north = -north := by
    refine space_ext hh ?_ ?_
    · change Q north 1 = -0
      nlinarith only [he,hh,sq_nonneg (Q north 2)]
    change Q north 2 = -0
    nlinarith only [he,hh,sq_nonneg (Q north 1)]
  have hd := h north ((Turn.tilt (-q)).act north)
  rw [hy,inner_neg_left,north_inner,north_inner] at hd
  have ht : (Turn.tilt (-q)).act north 0 < 1 := by
    simp only [Turn.tilt,Turn.meridian,north,triple_zero,triple_one,mul_one,mul_zero,sub_zero,
      neg_sq]
    rw [div_lt_iff₀ (by positivity)]
    linarith only [sq_pos_of_pos hq]
  linarith only [hd,ht]

theorem realizes (h : Preserves Q) (ha : Bornology.IsBounded A) (hr : Regular Q A) :
    Realizes Q A := by
  by_cases hn : -1 < Q north 0
  · exact regular_chart h hn ha hr
  obtain ⟨q,hq,ht⟩ := small_turn ha
  let S := Q ∘ (Turn.tilt (-q)).act
  have he : S ∘ (Turn.tilt q).act = Q := by
    funext x
    have hi : (Turn.tilt (-q)).act ((Turn.tilt q).act x) = x := by
      simpa only [neg_neg] using Turn.untilt (-q) x
    simp only [S,Function.comp_apply,hi]
  obtain ⟨g,hg⟩ := regular_chart (Preserves.comp h (Turn.tilt (-q)).inner)
    (exceptional h hn hq) ht.bounded (ht.transport hr he)
  rw [← he]
  exact ⟨_,ht.comp hg⟩

theorem Safe.chart {Q : Orth} (hr : Safe Q A) (ha : Bornology.IsBounded A) :
    Realizes Q A := realizes (fun _ _ => Q.inner_map_map ..) ha hr

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Stack.Rigid
end
