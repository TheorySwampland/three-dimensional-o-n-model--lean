module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Terminal.Port.Later

/-! Construct both one-tip cuts with the same physical shift and the same support list. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal.Port

open Set Real Metric Biarc
open Tip (east northward altitude)
open Bow.Shoulder (axis axis_dot)
open Latitude (belt widths)
open scoped RealInnerProductSpace Pointwise

variable {w d s t a b c r u v θ j m q : ℝ} {x y : Space} {z p : ℂ}

open Loop.Ratio (radius)
variable {X Y I J : ℝ → Set ℂ} {e : Bool}

structure Plan (θ w : ℝ) (X Y : ℝ → Set ℂ) : Prop where
  model : ∃ (d s a u : ℝ) (e : Bool), Span d a u w ∧ Visible d ∧
    ∀ r ∈ widths, Data e θ d s a u r w (X r) (Y r)
  later : ∀ r ∈ widths, ∀ t ∈ widths, r+K*w^2 < t → view θ r (Y r) ⊆ view θ t (X t)

theorem plan (h : Span d a u w) (hv : Visible d)
    (hm : ∀ r ∈ widths, Data e θ d s a u r w (X r) (Y r)) :
    Plan θ w X Y :=
  ⟨⟨d,s,a,u,e,h,hv,hm⟩,fun r hr t ht hh =>
    shifted h hr ht (hm r hr).small hh (hm r hr).right (hm t ht).left⟩

theorem make (hp : Plan θ w X Y) (h : Span d a u w) (hv : Visible d)
    (hj : j^2 = 1) (hm : ∀ r ∈ widths, Data e θ d s a u r w (X r) (Y r))
    (hf : ∀ r ∈ widths, Rim 4 K w (I r) ∧ Rim 4 K w (J r))
    (hi : ∀ r ∈ widths, X r ⊆ I r ∧ I r ⊆ J r ∧ J r ⊆ Y r)
    (hb : ∀ r ∈ widths, view θ r (J r) \ view θ r (I r) ⊆
      closedBall (anchor d s j r) (K*w)) :
    Cut 4 K θ w length I J := by
  refine ⟨⟨hf,?_,?_,anchor d s j,?_,hb⟩,0,0,e,by norm_num,by norm_num,?_⟩
  · intro r hr
    obtain ⟨_,hl,hu⟩ := hi r hr
    exact ⟨hl,hu.trans (hm r hr).inside⟩
  · intro r hr t ht hd
    exact (image_mono (hi r hr).2.2).trans ((hp.later r hr t ht hd).trans
      (image_mono (hi t ht).1))
  · intro r hr t ht
    exact (motion hv hj hr ht s).trans
      (mul_le_mul_of_nonneg_right (by norm_num [K]) (abs_nonneg _))
  intro r hr
  obtain ⟨hx,h₁,h₂⟩ := hi r hr
  have ha := hm r hr
  refine ⟨anchor d s j r,?_⟩
  obtain ⟨f,g,hg⟩ := shoulder ha.small hr hj hv h
    (ha.between hx (h₁.trans h₂)) (ha.between (hx.trans h₁) h₂)
  exact ⟨f,g,hb r hr,by rwa [add_zero]⟩

theorem Plan.cuts (h : Plan θ w X Y) (ht : θ ∈ belt) :
    ∃ I : ℝ → Set ℂ, Cut 4 K θ w length X I ∧ Cut 4 K θ w length I Y := by
  obtain ⟨d,s,a,u,e,hp,hv,hm⟩ := h.model
  let I (r : ℝ) := middle θ d s r (X r) (Y r)
  refine ⟨I,make h hp hv (by norm_num : (1:ℝ)^2 = 1) hm ?_ ?_ (fun r hr => (hm r hr).first),
    make h hp hv (by norm_num : (-1:ℝ)^2 = 1) hm ?_ ?_ (fun r hr => (hm r hr).last)⟩
  · intro r hr
    have g := hm r hr
    exact ⟨g.rim _ g.open_left subset_union_left,g.rim_middle ht⟩
  · exact fun r hr => ⟨Subset.rfl,(hm r hr).inclusions⟩
  · intro r hr
    have g := hm r hr
    exact ⟨g.rim_middle ht,g.rim _ g.open_right subset_union_right⟩
  exact fun r hr => ⟨(hm r hr).inclusions.1,(hm r hr).inclusions.2,Subset.rfl⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal.Port
end
