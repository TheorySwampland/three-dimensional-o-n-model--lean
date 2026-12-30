module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Biarc.Speed
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The curvature map has uniform distortion for a fixed positive
time, independently of the chord length. We include chord length zero
when bounding its derivatives. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Biarc

open Real Set
open scoped NNReal

theorem compact_launch : IsCompact launch := by
  have hc : IsClosed launch := by
    exact (isClosed_le continuous_fst.abs continuous_const).inter
      ((isClosed_le continuous_snd.abs continuous_const).inter
        (isClosed_le continuous_const (continuous_fst.sub continuous_snd).abs))
  exact (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset hc
    (show launch ⊆ Icc (-10) 10 ×ˢ Icc (-10) 10 from fun _ hp =>
      ⟨abs_le.mp hp.1,abs_le.mp hp.2.1⟩)

private def drift (x : (ℝ × ℝ) × ℝ × ℝ) := (1+x.2.2*ratio x.1 x.2.1)⁻¹

private theorem drift_smooth {x : (ℝ × ℝ) × ℝ × ℝ} (hx : x ∈ launch ×ˢ small ×ˢ small) :
    ContDiffAt ℝ 1 drift x := by
  have hd : 0 < 1+x.2.2*ratio x.1 x.2.1 :=
    lt_of_lt_of_le (by norm_num) (denominator hx.1 hx.2.1 hx.2.2).1
  have h₁ : 0 < 1 - (1+x.1.1^2)*x.2.1^2/4 :=
    lt_of_lt_of_le (by norm_num) (root_lower hx.1.1 hx.2.1)
  have h₂ : 0 < 1 - (1+x.1.2^2)*x.2.1^2/4 :=
    lt_of_lt_of_le (by norm_num) (root_lower hx.1.2.1 hx.2.1)
  unfold drift
  refine ContDiffAt.inv ?_ hd.ne'
  unfold ratio spread side
  fun_prop (disch := first | exact gap hx.1 | exact h₁.ne' | exact h₂.ne' | positivity)

private theorem drift_lip : ∃ K, LipschitzOnWith K drift (launch ×ˢ small ×ˢ small) := by
  have hs : IsCompact small := isCompact_Icc
  refine LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (compact_launch.prod (hs.prod hs)) ?_
  intro x hx
  obtain ⟨K,U,hu,h⟩ := (drift_smooth hx).exists_lipschitzOnWith
  exact ⟨K,U,mem_nhdsWithin_of_mem_nhds hu,h⟩

private theorem drift_time : ∃ l ∈ small, 0 < l ∧ ∀ w ∈ small, ∀ t ∈ Icc 0 l,
    ∀ p ∈ launch, ∀ q ∈ launch, |clock p w t - clock q w t| ≤ dist p q / 2 := by
  obtain ⟨K,hK⟩ := drift_lip
  let l := min (1/1000:ℝ) (1/(2*(K+1:ℝ)))
  have hl : 0 < l := by unfold l; positivity
  refine ⟨l,⟨hl.le,min_le_left ..⟩,hl,fun w hw t ht p hp q hq => ?_⟩
  have ht' : t ∈ small := ⟨ht.1,ht.2.trans (min_le_left ..)⟩
  have h := hK.dist_le_mul (p,w,t) ⟨hp,hw,ht'⟩ (q,w,t) ⟨hq,hw,ht'⟩
  rw [Real.dist_eq,Prod.dist_eq,dist_self,max_eq_left dist_nonneg] at h
  have hb := (le_div_iff₀ (by positivity : 0 < 2*(K+1:ℝ))).mp (ht.2.trans (min_le_right ..))
  have ha : t*(K:ℝ) ≤ 1/2 := by linarith only [hb,ht.1]
  rw [clock,clock,div_eq_mul_inv,div_eq_mul_inv,← mul_sub,abs_mul,abs_of_nonneg ht.1]
  refine (mul_le_mul_of_nonneg_left h ht.1).trans ?_
  rw [← mul_assoc]
  linarith only [mul_le_mul_of_nonneg_right ha (dist_nonneg (x := p) (y := q))]

private theorem distort {x y z : ℝ} (hz : |z| ≤ max |x| |y| / 2) :
    max |x| |y+z| ≤ 2*max |x| |y| ∧ max |x| |y| ≤ 2*max |x| |y+z| := by
  have h₁ := abs_add_le y z
  have h₂ := abs_sub_abs_le_abs_sub y (y+z)
  rw [show y-(y+z) = -z by ring,abs_neg] at h₂
  have h₃ : max |x| |y| ≤ max |x| |y+z| + |z| :=
    max_le ((le_max_left ..).trans (le_add_of_nonneg_right (abs_nonneg _)))
      (by linarith only [h₂,le_max_right |x| |y+z|])
  refine ⟨max_le ?_ ?_,by linarith only [h₃,hz]⟩
  · linarith only [le_max_left |x| |y|,abs_nonneg x]
  · linarith only [h₁,hz,le_max_right |x| |y|,abs_nonneg y]

theorem uniform_time : ∃ l ∈ small, 0 < l ∧ ∀ w ∈ small, ∀ t ∈ Icc 0 l,
    LipschitzOnWith 2 (pair w t) launch ∧
    ∀ p ∈ launch, ∀ q ∈ launch, dist p q ≤ 2 * dist (pair w t p) (pair w t q) := by
  obtain ⟨l,hl,hp,h⟩ := drift_time
  refine ⟨l,hl,hp,fun w hw t ht => ?_⟩
  have hu := h w hw t ht
  have hv (p : ℝ × ℝ) (hp : p ∈ launch) (q : ℝ × ℝ) (hq : q ∈ launch) :
      dist (pair w t p) (pair w t q) ≤ 2*dist p q ∧
      dist p q ≤ 2*dist (pair w t p) (pair w t q) := by
    have hc := hu p hp q hq
    rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq] at hc
    simp only [pair,Prod.dist_eq,Real.dist_eq,add_sub_add_right_eq_sub]
    rw [show p.2+clock p w t - (q.2+clock q w t) =
      p.2-q.2 + (clock p w t-clock q w t) by ring]
    exact distort hc
  refine ⟨LipschitzOnWith.of_dist_le_mul fun p hp q hq => ?_,fun p hp q hq => (hv p hp q hq).2⟩
  simpa using (hv p hp q hq).1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Biarc
end
