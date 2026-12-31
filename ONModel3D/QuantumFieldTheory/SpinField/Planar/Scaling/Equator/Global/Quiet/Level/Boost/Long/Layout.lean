module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Boost.Long.Site
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Biarc.Shift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Place the two pivots on opposite sides of the moving edge.
Their charts are close and point in opposite directions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Boost.Long

open Real Set Biarc Pivot

variable {c a s w p m r x u e l : ℝ} {f k : Frame}

def small (p : ℝ) := 10^5*p
def large (a s : ℝ) := 10^12*(a+s)

def Front (f : Frame) (c a s w p m r : ℝ) :=
  Site f (start c a s) r p w m (small p) (r-100*p) w 1

def Back (k : Frame) (c a s w p m r : ℝ) :=
  Site k (start c a s) r p w m (large a s) (r+100*p) 0 (-1)

theorem Size.sites (h : Size c a s w p m)
    (hr : r ∈ Ico (start c a s+10^7*p) (stop c a s)) :
    ∃ f k, Front f c a s w p m r ∧ Back k c a s w p m r := by
  have hl : |start c a s| ≤ 2/5 := axis_bound h.endpoints.1
  have hu : |stop c a s| ≤ 2/5 := axis_bound h.endpoints.2
  have he : |r| ≤ 2/5 := abs_le.mpr
    ⟨by linarith only [hr.1,(abs_le.mp hl).1,h.small],hr.2.le.trans (abs_le.mp hu).2⟩
  have hh : 100*p ≤ 1/10 := by linarith only [h.pitch,h.depth.2]
  have hf : |r-100*p| ≤ 1/2 := abs_le.mpr
    ⟨by linarith only [hh,(abs_le.mp he).1],by linarith only [(abs_le.mp he).2,h.small]⟩
  have hk : |r+100*p| ≤ 1/2 := abs_le.mpr
    ⟨by linarith only [h.small,(abs_le.mp he).1],by linarith only [(abs_le.mp he).2,hh]⟩
  have hw : |w| ≤ 1/2 := by
    rw [abs_of_pos h.thickness]
    linarith only [h.width,h.depth.2]
  obtain ⟨f,hf'⟩ := make hf hw (show (1:ℝ)^2 = 1 by norm_num)
  obtain ⟨k,hk'⟩ := make hk (show |(0:ℝ)| ≤ 1/2 by norm_num)
    (show (-1:ℝ)^2 = 1 by norm_num)
  have h₁ : |start c a s| ≤ 1/2 := hl.trans (by norm_num)
  have h₂ : |r| ≤ 1/2 := he.trans (by norm_num)
  have h₃ : 10^7*p ≤ r-start c a s := by linarith only [hr.1]
  refine ⟨f,k,⟨hf',.inl ⟨rfl,rfl⟩,by ring,h.small,h.slope,h.rising,h.flat,le_rfl,?_,
    h₁,h₂,h₃⟩,⟨hk',.inr ⟨rfl,rfl,?_⟩,by ring,h.small,h.slope,h.rising,h.flat,?_,?_,h₁,h₂,h₃⟩⟩
  · unfold Long.small
    linarith only [h.pitch,h.depth.2]
  · unfold large
    linarith only [h.length.2,hr.2,h.span.1,h.depth.1]
  · unfold large
    linarith only [h.span.1,h.pitch,h.small]
  unfold large
  linarith only [h.span.2,h.depth.2]

theorem apart (hf : Guide f (r-100*p) w 1) (hk : Guide k (r+100*p) 0 (-1))
    (hp : 0 < p) (hw : 0 < w) (hu : w ≤ p) : ‖k.base-f.base‖ ≤ 500*p := by
  have h₁ : |run (r-100*p) k.base| ≤ 200*p := by
    rw [run,hk.back,show -(-(r+100*p)*k.base 1)-(r-100*p)*k.base 1 = 200*p*k.base 1 by ring,
      abs_mul,abs_of_pos (mul_pos (by norm_num) hp)]
    exact mul_le_of_le_one_right (by positivity) (coord k.norm_base 1)
  have h₂ : |k.base 2-w*k.base 1| ≤ p := by
    rw [hk.high,zero_mul,zero_sub,abs_neg,abs_mul,abs_of_pos hw]
    exact (mul_le_of_le_one_right hw.le (coord k.norm_base 1)).trans hu
  refine (hf.near (by linarith only [hk.seat] : 0 < k.base 1)).trans ?_
  rw [k.norm_base,sub_self,abs_zero]
  linarith only [hp,h₁,h₂]

theorem opposite_norm (hf : Guide f (r-100*p) w 1) (hk : Guide k (r+100*p) 0 (-1))
    (hw : 0 < w) : ‖f.tangent+k.tangent‖ ≤ 2*w+‖k.base-f.base‖ := by
  have he : k.normal 2 = 1 := by
    have hh := square k.normal
    rw [hk.pole,hk.right,k.norm_normal] at hh
    rw [← sq_eq_sq₀ (by linarith only [hk.up]) zero_le_one]
    linarith only [hh]
  have hi : |f.normal 1| ≤ w := by
    rw [hf.right,abs_mul,abs_neg,abs_of_pos hw]
    exact mul_le_of_le_one_right hw.le (coord f.norm_normal 2)
  have hj : ‖f.normal-k.normal‖ ≤ 2*w := by
    have hh := abs_norm_sub_norm_le f.normal ((f.normal 2) • k.normal)
    have hm : ‖f.normal-(f.normal 2) • k.normal‖ ≤ w := by
      refine (vector_bound _).trans ?_
      simp only [PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul,hf.pole,hk.pole,hk.right,he,neg_zero,
        mul_zero,mul_one,sub_self,sub_zero,abs_zero,zero_add,add_zero]
      exact hi
    refine (vector_bound _).trans ?_
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by linarith only [hf.up] : 0 < f.normal 2),
      f.norm_normal,k.norm_normal,mul_one] at hh
    simp only [PiLp.sub_apply,hf.pole,hk.pole,hk.right,he,neg_zero,zero_mul,
      sub_self,sub_zero,abs_zero,zero_add]
    rw [abs_sub_comm]
    linarith only [hi,hh,hm]
  rw [Frame.tangent,Frame.tangent,hf.hand,hk.hand,one_smul,neg_one_smul,← sub_eq_add_neg,
    skew_sub]
  refine (norm_add_le ..).trans ((add_le_add (norm_skew_le ..) (norm_skew_le ..)).trans ?_)
  rw [f.norm_base,k.norm_normal,mul_one,one_mul,norm_sub_rev f.base]
  exact add_le_add hj le_rfl

theorem Size.connect (h : Size c a s w p m) (hf : Front f c a s w p m r)
    (hk : Back k c a s w p m r) : Relay f k (Long.small p) (large a s) p := by
  have hw : w ≤ p := by linarith only [h.narrow,h.small]
  have ht := apart hf.guide hk.guide h.small h.thickness hw
  have hh := opposite_norm hf.guide hk.guide h.thickness
  unfold Long.small large
  refine ⟨h.small,?_,?_,?_,?_,?_⟩ <;>
    linarith only [h.small,h.pitch,h.depth.2,h.span.1,h.span.2,hw,ht,hh]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Boost.Long
end
