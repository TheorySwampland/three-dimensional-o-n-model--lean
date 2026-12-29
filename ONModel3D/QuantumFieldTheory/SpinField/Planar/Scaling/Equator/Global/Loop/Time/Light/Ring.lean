module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Ring.Port.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Ring.Loop
import Mathlib.Tactic.Linarith

/-! # A three-sided cut in the lower part of a rectangular room -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light

open Set Rim Rim.Slit
open Arm.Slot.Step.Jump

theorem belt {W H w h s R q : ℝ} (hq : 0 < q) (hu : q ≤ 1/8000) (hs : 0 < s)
    (hw : 0 < w) (hh : 0 < h) (hx : w+2*s ≤ W) (hy : h+2*s ≤ H)
    (hwR : W ≤ R) (hhR : H ≤ R) :
    Nonempty (Ring.Belt Bool q s R (Flat.bar w h) (Flat.bottom W H) (Flat.room W H)ᶜ) := by
  let x (i : Bool) := if i then w+s else -(w+s)
  have hx' (i : Bool) : |x i| = w+s := by
    cases i
    · change |-(w+s)| = w+s
      rw [abs_neg,abs_of_pos (add_pos hw hs)]
    exact abs_of_pos (add_pos hw hs)
  have local_room (i : Bool) (z : ℂ) (hz : ‖z - Complex.mk (x i) 0‖ < 2*ρ*s) :
      z ∈ Flat.room W H ∧ w ≤ |z.re| := by
    have hu' : 2*ρ*s < s := by unfold ρ; linarith only [hs]
    have ha : |z.re-x i| < s := (close_of_norm hz).1.trans hu'
    have hb : |z.im-0| < s := (close_of_norm hz).2.trans hu'
    rw [sub_zero] at hb
    have hc := abs_sub_abs_le_abs_sub z.re (x i)
    have hd := abs_sub_abs_le_abs_sub (x i) z.re
    rw [abs_sub_comm (x i)] at hd
    rw [hx'] at hc hd
    exact ⟨⟨by linarith only [hc,ha,hx],by linarith only [hb,hy,hh,hs]⟩,
      by linarith only [hd,ha]⟩
  let u (i : Bool) : Port s (Flat.bar w h) (Flat.bottom W H) (Flat.room W H)ᶜ := {
    p := ⟨x i,0⟩
    e := -1
    unit := by simp
    localC := by
      intro z hz
      rw [mul_neg_one,Complex.neg_im,Complex.sub_im,neg_pos,sub_neg]
      exact and_iff_right (local_room i z hz).1
    localAT := by
      intro z hz
      obtain ⟨hr,hr'⟩ := local_room i z hz
      exact fun hm => hm.elim (fun he => hr'.not_gt he.1) (fun he => he hr) }
  have ha : ∀ z ∈ Flat.bar w h, Ring.Loop.depth (w+s) (h+s) z ≤ -(s/2) := by
    rintro z ⟨hz,h₀,h₁⟩
    unfold Ring.Loop.depth
    rw [abs_of_nonneg h₀]
    exact max_le (by linarith) (by linarith)
  have ht : ∀ z ∈ (Flat.room W H)ᶜ, s/2 ≤ Ring.Loop.depth (w+s) (h+s) z := by
    intro z hz
    by_contra! hd
    obtain ⟨hd₁,hd₂⟩ := max_lt_iff.mp hd
    exact hz ⟨by linarith only [hd₁,hx,hs],by linarith only [hd₂,hy,hs]⟩
  refine ⟨⟨Ring.Loop.W q s (w+s) (h+s) (Flat.bottom W H),
    Ring.Loop.K q s (w+s) (h+s) (Flat.bottom W H),0,u,?_,
    Ring.Loop.subset_W ..,Ring.Loop.subset_K ..,?_,?_,?_,?_,
    Ring.Loop.split hq hu hs ha ht,Ring.Loop.guard hq hu hs ha ht,?_⟩⟩
  · have hl : 6*ρ*s ≤ ‖(u false).p - (u true).p‖ := by
      apply separated
      change 6*ρ*s ≤ w+s - -(w+s)
      unfold ρ
      linarith only [hw,hs]
    intro i j hij
    cases i <;> cases j
    · exact False.elim (hij rfl)
    · exact hl
    · rwa [norm_sub_rev]
    exact False.elim (hij rfl)
  · exact disjoint_left.mpr fun z hz hz' => by linarith only [ha z hz,ht z hz',hs]
  · exact disjoint_left.mpr fun _ hz hm => hz.2.1.not_gt hm.2
  · exact disjoint_left.mpr fun _ hz hm => hz hm.1
  · intro z hz
    rw [sub_zero]
    exact Ring.Loop.extent hq hu hs (by linarith) (by linarith) (by linarith)
      (by linarith) ha z hz
  intro z hz hf y hy'
  obtain ⟨hd,hu'⟩ := cover_gap hq hu hs
  have h₀ : 0 ≤ y.im := le_of_not_gt fun he =>
    hy' (.inr ⟨by_contra fun h => hy' (.inl h),he⟩)
  by_contra! hd'
  have him : |z.im-y.im| < gap q s/1000 := (close_of_norm hd').2
  have hz₀ : z.im < 0 := hz.1.2
  have him' : |z.im-0| ≤ 4*(gap q s/1000) := by
    rw [sub_zero,abs_of_neg hz₀]
    linarith only [hd,h₀,(abs_lt.mp him).1]
  have ha' := abs_lt.mp hz.2
  have hv : |z.re| - (w+s) ≤ gap q s/100 := (le_max_left ..).trans ha'.2.le
  have ht' : -(gap q s/100) < |z.re|-(w+s) := by
    have hd₁ : |z.im| - (h+s) ≤ -(gap q s/100) := by
      rw [abs_of_neg hz₀]
      linarith only [hu',hh,hs,h₀,(abs_lt.mp him).1]
    exact (lt_max_iff.mp ha'.1).resolve_right hd₁.not_gt
  have near (i : Bool) (hi : |z.re-x i| ≤ gap q s/100) : False := by
    apply (hf i).not_gt
    refine (norm_bound z (u i).p).trans_lt ?_
    change |z.re-x i| + |z.im-0| < gap q s
    linarith only [hd,hi,him']
  rcases le_total 0 z.re with hz'|hz'
  · rw [abs_of_nonneg hz'] at hv ht'
    exact near true (abs_le.mpr ⟨ht'.le,hv⟩)
  rw [abs_of_nonpos hz'] at hv ht'
  apply near false
  change |z.re - -(w+s)| ≤ _
  exact abs_le.mpr ⟨by linarith only [hv],by linarith only [ht']⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light
end
