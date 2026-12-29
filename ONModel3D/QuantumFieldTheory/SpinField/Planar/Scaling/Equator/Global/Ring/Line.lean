module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Rim.Slit.Port
import Mathlib.Tactic.Linarith

/-! A straight slit through a locally rectangular conditioning set. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Ring.Line

open Set Rim Rim.Slit

variable {q s x H : ℝ} {A C T : Set ℂ}

def vertical (hq : 0 < q) (hu : q ≤ 1/8000) (hs : 0 < s) (hh : s/2 ≤ H)
    (ha : ∀ z ∈ A, x+s/2 ≤ z.re ∧ z.re ≤ x+10*s ∧ |z.im| ≤ 8*s)
    (hc : ∀ z : ℂ, |z.re-x| < s/2 → (z ∈ C ↔ |z.im| < H))
    (hb : ∀ z ∈ C, x ≤ z.re → z.re ≤ x+2*s ∧ |z.im| ≤ 4*s)
    (ht : ∀ z ∈ T, z.re ≤ x-s/2)
    (hac : Disjoint A C) (htc : Disjoint T C) :
    SlitData q s A C T := by
  let d := gap q s/1000
  obtain ⟨hd,hd'⟩ := cover_gap hq hu hs
  change 0 < d at hd
  change d < s/1000000 at hd'
  have off (z : ℂ) (hz : |z.re-x| < s/2) : z ∉ A ∪ T := by
    rintro (h|h)
    · linarith only [(ha z h).1,(abs_lt.mp hz).2]
    linarith only [ht z h,(abs_lt.mp hz).1,hs]
  have flat (z : ℂ) (t : ℝ) (hz : Close (2*ρ*s) z ⟨x,t⟩) :
      |z.re-x| < s/2 ∧ |z.im-t| < s/2 := by
    have he : 2*ρ*s < s/2 := by unfold ρ; linarith
    exact ⟨hz.1.trans he,hz.2.trans he⟩
  let low : Port s A C T := {
    p := ⟨x,-H⟩
    e := 1
    unit := norm_one
    localC := by
      intro z hz
      obtain ⟨h₁,h₂⟩ := flat z (-H) (close_of_norm hz)
      rw [hc z h₁,mul_one,Complex.sub_im,abs_lt]
      change -H < z.im ∧ z.im < H ↔ 0 < z.im - -H
      exact ⟨fun h => sub_pos.mpr h.1,fun h =>
        ⟨sub_pos.mp h,by linarith only [(abs_lt.mp h₂).2,hh,hs]⟩⟩
    localAT := fun z hz => off z (flat z (-H) (close_of_norm hz)).1 }
  let high : Port s A C T := {
    p := ⟨x,H⟩
    e := -1
    unit := by simp
    localC := by
      intro z hz
      obtain ⟨h₁,h₂⟩ := flat z H (close_of_norm hz)
      rw [hc z h₁,mul_neg_one,Complex.neg_im,Complex.sub_im,abs_lt,neg_pos,sub_neg]
      exact and_iff_right (by linarith only [(abs_lt.mp h₂).1,hh,hs])
    localAT := fun z hz => off z (flat z H (close_of_norm hz)).1 }
  let W := {z ∈ C | x ≤ z.re ∧ z.re ≤ x+d}
  let K := {z ∈ C | x+d < z.re}
  have kid (z : ℂ) (hz : z ∈ K) : z ∈ C \ W :=
    ⟨hz.1, fun h => hz.2.not_ge h.2.2⟩
  refine ⟨W,K,⟨x,0⟩,low,high,?_,fun _ h => h.1,fun z hz => kid z hz,
    disjoint_left.mpr (fun z hz ht' => by linarith only [(ha z hz).1,ht z ht',hs]),hac,htc,
    ?_,?_,?_,?_⟩
  · refine le_trans ?_ (Complex.abs_im_le_norm (low.p-high.p))
    change 6*ρ*s ≤ |-H-H|
    unfold ρ
    linarith only [neg_le_abs (-H-H),hh,hs]
  · intro z hz
    have he : |z.re-x| ≤ 10*s ∧ |z.im| ≤ 8*s := by
      rcases hz with (hz|hz)|hz
      · obtain ⟨hl,hu',hv⟩ := ha z hz
        exact ⟨abs_le.mpr ⟨by linarith,by linarith⟩,hv⟩
      · obtain ⟨hl,hy⟩ := hb z hz.1 (by linarith only [hz.2,hd])
        exact ⟨abs_le.mpr ⟨by linarith only [hz.2,hd,hs],by linarith⟩,by linarith⟩
      obtain ⟨hl,hy⟩ := hb z hz.1 hz.2.1
      exact ⟨abs_le.mpr ⟨by linarith only [hz.2.1,hs],by linarith⟩,by linarith⟩
    refine (norm_bound _ _).trans ?_
    change |z.re-x| + |z.im-0| ≤ _
    rw [sub_zero]
    linarith only [he.1,he.2,hs]
  · intro z hz y hy
    have hz' : x+d < z.re := hz.elim (fun h => by linarith only [(ha z h).1,hd',hs])
      (fun h => h.2)
    have hy' : y.re ≤ x := by
      rcases hy with hy|hy
      · linarith only [ht y hy,hd',hs]
      have hw : ¬ (x ≤ y.re ∧ y.re ≤ x+d) := fun h => hy.1.2 ⟨hy.1.1,h⟩
      have hk : ¬ x+d < y.re := fun h => hy.2 ⟨hy.1.1,h⟩
      exact le_of_not_gt fun h => hw ⟨h.le,le_of_not_gt hk⟩
    refine le_trans ?_ (Complex.abs_re_le_norm (z-y))
    change d ≤ |z.re-y.re|
    exact (by linarith only [hz',hy',hd] : d ≤ z.re-y.re).trans (le_abs_self _)
  · intro z hz y hy
    apply le_of_not_gt
    intro h
    have h₁ : |z.re-y.re| < d := (close_of_norm h).1
    have h₂ : |z.re-x| ≤ d := abs_le.mpr ⟨by linarith only [hz.2.1,hd],by linarith only [hz.2.2]⟩
    apply off y _ hy
    exact abs_lt.mpr ⟨by linarith [(abs_lt.mp h₁).2,(abs_le.mp h₂).1],
      by linarith [(abs_lt.mp h₁).1,(abs_le.mp h₂).2]⟩
  intro z hz hl hh' y hy
  apply le_of_not_gt
  intro h
  obtain ⟨hre,him⟩ := close_of_norm h
  change |z.re-y.re| < d at hre
  change |z.im-y.im| < d at him
  have h₁ : |z.re-x| ≤ d := abs_le.mpr ⟨by linarith only [hz.2.1,hd],by linarith only [hz.2.2]⟩
  have h₂ : |y.re-x| < s/2 := abs_lt.mpr
    ⟨by linarith [(abs_lt.mp hre).2,(abs_le.mp h₁).1],
      by linarith [(abs_lt.mp hre).1,(abs_le.mp h₁).2]⟩
  have h₃ := abs_lt.mp ((hc z (by linarith)).mp hz.1)
  have h₄ : ¬ |y.im| < H := fun h => hy (.inr ((hc y h₂).mpr h))
  apply h₄
  apply abs_lt.mpr
  constructor
  · by_contra! hf
    apply hl.not_gt
    exact caught hd rfl (by linarith only [h₁,hd])
      (abs_le.mpr ⟨by linarith only [hd,h₃.1],by linarith only [hf,(abs_lt.mp him).2,hd]⟩)
  by_contra! hf
  apply hh'.not_gt
  exact caught hd rfl (by linarith only [h₁,hd])
    (abs_le.mpr ⟨by linarith only [hf,(abs_lt.mp him).1,hd],by linarith only [h₃.2,hd]⟩)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Ring.Line
end
