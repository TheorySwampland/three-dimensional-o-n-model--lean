module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Corner.Chart.Flatten
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A choice of pole in a prescribed gap between two angular regions.
After flattening, their horizontal coordinates lie in disjoint bounded
intervals. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Corner.Chart

open Filter Metric Set
open Complex (I)
open UniqueCFT.Geometry.Pulse (above)
open scoped ComplexConjugate Topology

variable {p v : Circle} {r s k : ℝ}

/-- Orient the centre so the lower pole is at distance k. -/
theorem centre (hk : 0 < k) (hu : k < 2) :
    ∃ v : Circle, 0 < (v:ℂ).re ∧ dist (-I) (v:ℂ) = k := by
  let y := k^2/2-1
  have hp : 0 < 1 - y^2 := by
    have hh : -1 < y ∧ y < 1 := by
      unfold y
      constructor <;> nlinarith only [hk,hu]
    nlinarith only [hh.1,hh.2]
  let z : ℂ := ⟨Real.sqrt (1-y^2),y⟩
  have hn : ‖z‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [Complex.sq_norm,Complex.normSq_mk]
    rw [← sq,Real.sq_sqrt hp.le]
    ring
  refine ⟨⟨z,mem_sphere_zero_iff_norm.mpr hn⟩,Real.sqrt_pos.mpr hp,?_⟩
  change dist (-I) z = k
  rw [dist_comm,Complex.dist_eq,sub_neg_eq_add]
  apply (sq_eq_sq₀ (norm_nonneg _) hk.le).mp
  rw [distance_sq,hn]
  change _ + 2*y = _
  unfold y
  ring

private theorem line (v p : Circle) (hp : (p:ℂ) ≠ -I) :
    ‖(p:ℂ)+I‖^2 * ((v:ℂ).re * (flatten p).re + (v:ℂ).im) =
      dist (-I) (v:ℂ)^2 - dist p v^2 := by
  have hp' := Circle.normSq_coe p
  rw [Complex.normSq_apply] at hp'
  rw [mul_add,mul_left_comm _ (v:ℂ).re,flatten_real hp,distance_sq,Circle.norm_coe]
  change _ = dist (-I) (v:ℂ)^2 - dist (p:ℂ) (v:ℂ)^2
  simp only [Complex.dist_eq,Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
    Complex.neg_re,Complex.neg_im,Complex.I_re,Complex.I_im]
  linear_combination hp'

/-- A compact set on one side of a point fits in an interval strictly
on that side. -/
private theorem interval {A : Set ℝ} (ha : IsCompact A) (hs : ∀ x ∈ A, k < x) :
    ∃ x a : ℝ, 0 < a ∧ k < x-a ∧ ∀ u ∈ A, |u-x| < a := by
  obtain ⟨u,hu,hlo⟩ := (ha.insert (k+1)).exists_isLeast (insert_nonempty _ _)
  obtain ⟨v,_,hhi⟩ := (ha.insert (k+1)).exists_isGreatest (insert_nonempty _ _)
  have hku : k < u := by
    rcases hu with rfl | h
    · exact lt_add_one _
    · exact hs _ h
  have huv := hhi hu
  let l := (k+u)/2
  refine ⟨(l+v+1)/2,(v+1-l)/2,?_,?_,fun w hw => ?_⟩
  · unfold l
    linarith only [hku,huv]
  · unfold l
    linarith only [hku]
  · have hw' := mem_insert_of_mem (k+1) hw
    rw [abs_lt]
    unfold l
    constructor <;> linarith only [hku,hlo hw',hhi hw']

def Placed (S : Set Circle) (x a : ℝ) : Prop :=
  ∀ p ∈ S, (p:ℂ) ≠ -I ∧ |(flatten p).re-x| < a

theorem place (hr : 0 ≤ r) (hrs : r < s) (hs : s ≤ 2) :
    ∃ (v : Circle) (x y a b : ℝ), 0 < a ∧ 0 < b ∧ a+b < |x-y| ∧
      Placed (closedBall v r) x a ∧ Placed (ball v s)ᶜ y b := by
  obtain ⟨k,hk,hk'⟩ := exists_between hrs
  obtain ⟨v,hv,h₀⟩ := centre (hr.trans_lt hk) (hk'.trans_le hs)
  let F (p : Circle) := (flatten p).re
  let t := -(v:ℂ).im / (v:ℂ).re
  have hc (p : Circle) (hp : (p:ℂ) ≠ -I) : ContinuousAt F p :=
    Complex.continuous_re.continuousAt.comp_of_eq
      ((continuousAt_flatten hp).comp_of_eq continuous_subtypeVal.continuousAt rfl) rfl
  have he (p : Circle) (hp : dist p v ≠ k) : (p:ℂ) ≠ -I := by
    intro h
    apply hp
    change dist (p:ℂ) (v:ℂ) = k
    rwa [h]
  have h₁ (p : Circle) (hp : p ∈ closedBall v r) : (p:ℂ) ≠ -I ∧ t < F p := by
    have hl := (mem_closedBall.mp hp).trans_lt hk
    have hn := he p hl.ne
    have h := line v p hn
    rw [h₀] at h
    have hh := sub_pos.mpr (pow_lt_pow_left₀ hl dist_nonneg two_ne_zero)
    rw [← h] at hh
    have hi := pos_of_mul_pos_right hh (sq_nonneg _)
    refine ⟨hn,(div_lt_iff₀ hv).mpr ?_⟩
    unfold F
    linarith only [hi]
  have h₂ (p : Circle) (hp : p ∈ (ball v s)ᶜ) : (p:ℂ) ≠ -I ∧ -t < -F p := by
    have hl := hk'.trans_le (not_lt.mp (mt mem_ball.mpr hp))
    have hn := he p hl.ne'
    have h := line v p hn
    rw [h₀] at h
    have hh := sub_neg.mpr (pow_lt_pow_left₀ hl (hr.trans hk.le) two_ne_zero)
    rw [← h] at hh
    have hi := neg_of_mul_neg_right hh (sq_nonneg _)
    refine ⟨hn,neg_lt_neg ((lt_div_iff₀ hv).mpr ?_)⟩
    unfold F
    linarith only [hi]
  have ha : IsCompact (F '' closedBall v r) :=
    (isCompact_closedBall v r).image_of_continuousOn
      fun p hp => (hc p (h₁ p hp).1).continuousWithinAt
  have hb : IsCompact ((fun p => -F p) '' (ball v s)ᶜ) :=
    (isOpen_ball.isClosed_compl.isCompact).image_of_continuousOn
      fun p hp => (hc p (h₂ p hp).1).neg.continuousWithinAt
  obtain ⟨x,a,ha₀,ha₁,ha₂⟩ := interval ha (k := t) (by
    rintro _ ⟨p,hp,rfl⟩
    exact (h₁ p hp).2)
  obtain ⟨y,b,hb₀,hb₁,hb₂⟩ := interval hb (k := -t) (by
    rintro _ ⟨p,hp,rfl⟩
    exact (h₂ p hp).2)
  refine ⟨v,x,-y,a,b,ha₀,hb₀,?_,fun p hp => ⟨(h₁ p hp).1,ha₂ _ ⟨_,hp,rfl⟩⟩,
    fun p hp => ⟨(h₂ p hp).1,?_⟩⟩
  · exact lt_of_lt_of_le (by linarith only [ha₁,hb₁]) (le_abs_self _)
  · have hh := hb₂ _ ⟨p,hp,rfl⟩
    change |F p - -y| < b
    rw [sub_neg_eq_add,← abs_neg,neg_add]
    exact hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Corner.Chart
