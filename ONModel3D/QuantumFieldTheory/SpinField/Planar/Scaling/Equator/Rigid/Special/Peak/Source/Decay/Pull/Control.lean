module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Decay.Pull.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Inside the original ball the denominator stays near one. Outside eight radii its possible growth cannot restore the cutoff. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Decay

open Filter Real Set
open QFTInfra.Foundation (Point radius)
open Equator.Quiet.Profile.Insertion (cut cut_mem)
open scoped Topology

variable {g : Point 2 → Point 2} {k : Point 2 → ℝ} {x : Point 2}
    {C r : ℝ} {R : Point 2 → ℝ}

structure SmallScale (R : Point 2 → ℝ) (C r : ℝ) : Prop where
  size : 0 < r
  small : 8*r ≤ 1
  bound : 0 < C
  price : C*r ≤ 1/32
  variation : ∀ y, |R y - 1| ≤ C*(‖y‖ + ‖y‖^2)

theorem small_scale (hC : 0 < C) (hR : ∀ y, |R y - 1| ≤ C*(‖y‖ + ‖y‖^2)) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, SmallScale R C r := by
  filter_upwards [Ioo_mem_nhdsGT (by positivity : 0 < (1:ℝ)/8),
    Ioo_mem_nhdsGT (by positivity : 0 < 1/32/C)] with r hr hr'
  exact ⟨hr.1,by linarith only [hr.2],hC,by
    rw [mul_comm]; exact ((lt_div_iff₀ hC).mp hr'.2).le,hR⟩

variable {y : Point 2}

theorem SmallScale.near (h : SmallScale R C r) (hy : ‖y‖ ≤ 8*r) :
    |R y - 1| ≤ 16*C*r := by
  have hd : ‖y‖^2 ≤ ‖y‖ := by
    rw [sq]
    exact mul_le_of_le_one_right (norm_nonneg _) (hy.trans h.small)
  refine (h.variation y).trans ?_
  rw [show 16*C*r = C*(16*r) by ring]
  exact mul_le_mul_of_nonneg_left (by linarith only [hd,hy]) h.bound.le

theorem SmallScale.safe (h : SmallScale R C r) (hy : ‖y‖ ≤ 8*r) : 1/2 ≤ R y := by
  linarith only [(abs_le.mp (h.near hy)).1,h.price]

theorem SmallScale.far (h : SmallScale R C r) (hy : 8*r ≤ ‖y‖) :
    8*r^2*R y ≤ radius y ^ 2 := by
  have hr := h.size
  have hc := h.bound
  have h₁ := pow_le_pow_left₀ (by positivity) hy 2
  have h₂ := mul_le_mul h.price hy (by positivity) (by norm_num)
  have h₃ := mul_le_mul h.price h.small (by positivity) (by norm_num)
  have h₄ : R y ≤ 1 + C*(‖y‖ + ‖y‖^2) := by linarith only [(abs_le.mp (h.variation y)).2]
  refine le_trans ?_ (pow_le_pow_left₀ (norm_nonneg _) (Collision.norm_le_radius y) 2)
  linarith only [h₁,mul_le_mul_of_nonneg_right h₂ (norm_nonneg y),
    mul_le_mul_of_nonneg_right h₃ (sq_nonneg ‖y‖),
    mul_le_mul_of_nonneg_left h₄ (sq_nonneg r),sq_nonneg ‖y‖]

theorem SmallScale.core (h : SmallScale R C r) (hy : ‖y‖ ≤ r/2) :
    radius y^2 ≤ 4*r^2*R y := by
  have hr := h.size
  have h₁ := (Collision.Ring.radius_le_two_norm y).trans (show 2*‖y‖ ≤ r by linarith only [hy])
  have h₂ := h.safe (show ‖y‖ ≤ 8*r by linarith only [hr,hy])
  linarith only [pow_le_pow_left₀ (show 0 ≤ radius y from Real.sqrt_nonneg _) h₁ 2,
    mul_le_mul_of_nonneg_left h₂ (sq_nonneg r),sq_nonneg r]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Decay
end
end

/-! The pulled cutoff has the prescribed plateau and support, including continuity across the excluded pole. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Decay

open Filter Real Set
open QFTInfra.Foundation (Point radius)
open Equator.Quiet.Profile.Insertion (cut cut_mem)
open scoped Topology

variable {g : Point 2 → Point 2} {k : Point 2 → ℝ} {x : Point 2}
    {C r : ℝ} {R : Point 2 → ℝ}

variable {y : Point 2}

theorem RatioAt.formula (h : RatioAt g k x R) (hx : 0 < k x) (hR : 0 < R y) (hr : 0 < r) :
    pull g k x r y = smoothTransition (2-radius y^2/(4*r^2*R y)) := by
  rw [pull,ite_eq_left ((h.domain _).mpr hR),cut,h.metric y hR]
  congr 2
  field_simp

theorem RatioAt.outer (h : RatioAt g k x R) (hx : 0 < k x)
    (hs : SmallScale R C r) (hy : 8*r ≤ ‖y‖) : pull g k x r y = 0 := by
  by_cases hp : 0 < R y
  · rw [h.formula hx hp hs.size]
    refine smoothTransition.zero_of_nonpos (sub_nonpos.mpr ((le_div_iff₀ ?_).mpr ?_))
    · have := hs.size
      positivity
    · linarith only [hs.far hy]
  rw [pull,ite_eq_right (mt (h.domain _).mp hp)]

theorem RatioAt.shape (h : RatioAt g k x R) (hx : 0 < k x)
    (hs : SmallScale R C r) : Shape r (pull g k x r) := by
  have hr := hs.size
  refine ⟨hr,?_,?_,fun _ hy => h.outer hx hs hy,?_⟩
  · intro y
    unfold pull
    split
    · exact cut_mem _ _
    · exact ⟨le_rfl,zero_le_one⟩
  · intro y hy
    have hp : 0 < R y := lt_of_lt_of_le (by norm_num) (hs.safe (by linarith only [hy,hr]))
    rw [h.formula hx hp hr]
    refine smoothTransition.one_of_one_le ?_
    have hd := (div_le_one (show 0 < 4*r^2*R y by positivity)).mpr (hs.core hy)
    linarith only [hd]
  refine continuous_iff_continuousAt.mpr fun y => ?_
  by_cases hy : 8*r < ‖y‖
  · refine (continuousAt_const (y := (0:ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds hy)] with z hz
    exact h.outer hx hs hz.le
  have hp : 0 < R y := lt_of_lt_of_le (by norm_num) (hs.safe (le_of_not_gt hy))
  have hc : ContinuousAt (fun z => smoothTransition (2-radius z^2/(4*r^2*R z))) y := by
    have hg := h.continuous
    have hn : Continuous fun z : Point 2 => radius z ^ 2 :=
      Equator.Quiet.Sphere.smooth_radius.continuous
    exact smoothTransition.continuous.continuousAt.comp
      (continuousAt_const.sub (hn.continuousAt.div (continuousAt_const.mul hg.continuousAt)
        (by exact (show 0 < 4*r^2*R y by positivity).ne')))
  exact hc.congr_of_eventuallyEq ((h.continuous.continuousAt.eventually
    (lt_mem_nhds hp)).mono fun _ hz => h.formula hx hz hr)

theorem RatioAt.close (h : RatioAt g k x R) (hx : 0 < k x)
    (hs : SmallScale R C r) {K : ℝ} (hK : 0 < K)
    (hl : ∀ a b, |smoothTransition a - smoothTransition b| ≤ K * |a - b|) (y : Point 2) :
    |pull g k x r y - cut r y| ≤ (K*64*16*C*2)*r := by
  have hr := hs.size
  have hc := hs.bound
  by_cases hy : 8*r ≤ ‖y‖
  · rw [h.outer hx hs hy,(round hr).outer _ hy,sub_self,abs_zero]
    positivity
  have hn := (lt_of_not_ge hy).le
  have hp : 0 < R y := lt_of_lt_of_le (by norm_num) (hs.safe hn)
  let q := radius y ^ 2 / (4*r^2)
  have hq : q ≤ 64 := by
    apply (div_le_iff₀ (by positivity : 0 < 4*r^2)).mpr
    have hd := (Collision.Ring.radius_le_two_norm y).trans (show 2*‖y‖ ≤ 16*r by
      linarith only [hn])
    linarith only [pow_le_pow_left₀ (show 0 ≤ radius y from Real.sqrt_nonneg _) hd 2]
  rw [h.formula hx hp hr,cut]
  refine (hl _ _).trans ?_
  rw [show 2-radius y^2/(4*r^2*R y) - (2-radius y^2/(4*r^2)) = q*(R y-1)/R y by
    unfold q; field_simp; ring,abs_div,abs_mul,abs_of_pos hp,
    abs_of_nonneg (show 0 ≤ q by unfold q; positivity)]
  have hh := mul_le_mul hq (hs.near hn) (abs_nonneg _) (by norm_num)
  have hd : q*|R y-1|/R y ≤ 64*(16*C*r)*2 := by
    refine (div_le_iff₀ hp).mpr (hh.trans ?_)
    linarith only [mul_le_mul_of_nonneg_left (hs.safe hn)
      (show 0 ≤ 64*(16*C*r) by positivity)]
  exact (mul_le_mul_of_nonneg_left hd hK.le).trans_eq (by ring)

theorem distorts (h : ∀ x, 0 < k x → ∃ R, RatioAt g k x R) : Distorts g k := by
  intro x hx
  obtain ⟨R,hR⟩ := h x hx
  obtain ⟨C,hC,hc⟩ := hR.bound
  obtain ⟨K,hK,hl⟩ := transition_lipschitz
  exact ⟨K*64*16*C*2,by positivity,(small_scale hC hc).mono fun _ hs =>
    ⟨hR.shape hx hs,hR.close hx hs hK hl⟩⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Decay
end
