module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Stack.Rigid.Chart
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The elementary motions and their domain of regularity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Stack.Rigid

open Set Metric Real Biarc
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Geometry.Wedge (Motion conjugate)
open UniqueCFT.Entropy.Pulse (planeNet)
open scoped ComplexConjugate RealInnerProductSpace


open Refined.Latitude (center)

variable {A : Set ℂ} {q : ℝ}

theorem axial (ha : Bornology.IsBounded A) (u : Circle) :
    Chart (Turn.axial u).act A (fun z => (u:ℂ)*z) := by
  refine ⟨fun z _ => stereo_axial u z,(continuous_const.mul continuous_id).continuousOn,
    fun B _ ho => (rotation u).toHomeomorph.isOpenMap B ho,?_,?_⟩
  · exact (ha.isCompact_closure.image (continuous_const.mul continuous_id)).isBounded.subset
      (image_mono subset_closure)
  intro H _ _ _ G ξ hr _
  obtain ⟨U,hU,hx,hu⟩ := axial_action hr u
  exact ⟨U,hU,hx,fun B hb ho => hu B ho (ha.subset hb)⟩

def reflect (x : Space) := triple (x 0) (x 1) (-x 2)

theorem mirror (ha : Bornology.IsBounded A) : Chart reflect A conj := by
  refine ⟨?_,Complex.continuous_conj.continuousOn,
    fun B _ ho => Complex.conjLIE.toHomeomorph.isOpenMap B ho,?_,?_⟩
  · intro z _
    apply space_ext <;>
      simp only [reflect,triple_zero,triple_one,triple_two,stereo_zero,stereo_one,stereo_two,
        Complex.conj_re,Complex.conj_im,Complex.norm_conj,mul_neg,neg_div]
  · exact (ha.isCompact_closure.image Complex.continuous_conj).isBounded.subset
      (image_mono subset_closure)
  intro H _ _ _ G ξ _ hl
  obtain ⟨U,hU,hx,hu⟩ := hl
  exact ⟨U,hU,hx,fun B _ ho => hu B ho⟩

theorem tilt (ha : Bornology.IsBounded A) (hd : ∀ z ∈ closure A, 2-q*z ≠ 0) :
    Chart (Turn.tilt q).act A (center q) := by
  refine ⟨fun z hz => stereo_center (hd z (subset_closure hz)),?_,
    fun B hb ho => center_open ho (fun z hz => hd z (subset_closure (hb hz))),
    center_bounded ha hd,?_⟩
  · intro z hz
    unfold Latitude.center
    exact ContinuousAt.continuousWithinAt (ContinuousAt.div (by fun_prop) (by fun_prop)
      (hd z (subset_closure hz)))
  intro H _ _ _ G ξ hr _
  obtain ⟨U,hU,hx,hu⟩ := center_action hr q
  exact ⟨U,hU,hx,fun B hb ho => hu B ho (ha.subset hb) (fun z hz => hd z (closure_mono hb hz))⟩

theorem no_pole (h : Regular (Turn.tilt q).act A) : ∀ z ∈ closure A, 2-q*z ≠ 0 := by
  obtain ⟨ε,hε,hv⟩ := h
  have he (z : ℂ) : ⟪(Turn.tilt (-q)).act north,stereo z⟫ =
      (Turn.tilt q).act (stereo z) 0 := by
    rw [← (Turn.tilt q).inner,Turn.untilt,north_inner]
  have hc : Continuous (fun z => ⟪(Turn.tilt (-q)).act north,stereo z⟫) :=
    continuous_const.inner stereo_continuous
  have hu : closure A ⊆ {z | -1+ε ≤ ⟪(Turn.tilt (-q)).act north,stereo z⟫} :=
    closure_minimal (fun z hz => by rw [mem_ofPred_eq,he]; exact hv z hz)
      (isClosed_le continuous_const hc)
  intro z hz hn
  have ht := north_height (-q) z
  rw [Complex.ofReal_neg,neg_mul,← sub_eq_add_neg,hn,norm_zero,zero_pow (by decide : 2 ≠ 0),
    mul_zero] at ht
  have h₁ : 0 < 1 + ⟪(Turn.tilt (-q)).act north,stereo z⟫ := by
    linarith only [hε,show -1+ε ≤ ⟪(Turn.tilt (-q)).act north,stereo z⟫ from hu hz]
  exact (mul_pos h₁ (by positivity)).ne' ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Stack.Rigid
end
