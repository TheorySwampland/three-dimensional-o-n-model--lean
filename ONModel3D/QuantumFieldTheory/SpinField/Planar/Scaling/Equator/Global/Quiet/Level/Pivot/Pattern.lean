module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Pivot.Curve
import Mathlib.Tactic.Linarith

/-! Four circular supports give at most twelve marks. Between them
the ordering of the four lower regions is constant. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Pivot

open Set Real

namespace Curve

variable {c : Fin 4 → Curve} {r : ℝ}

def junctions (c : Fin 4 → Curve) (r : ℝ) (J : Finset ℝ) :=
  ∀ i j x, |x| ≤ 2*r → c i ≠ c j → (c i).height x = (c j).height x → x ∈ J

theorem partition (h : ∀ i, (c i).Good r) :
    ∃ J : Finset ℝ, J.card ≤ 12 ∧ junctions c r J := by
  classical
  choose f hf he using fun p : Fin 4 × Fin 4 => (h p.1).marks (h p.2)
  let K := Finset.univ.filter (fun p : Fin 4 × Fin 4 => p.1 < p.2)
  have hk : K.card = 6 := by decide
  refine ⟨K.biUnion f,(Finset.card_biUnion_le_card_mul K f 2 (fun i _ => hf i)).trans
    (by rw [hk]),?_⟩
  intro i j x hx hn hm
  rw [Finset.mem_biUnion]
  rcases lt_trichotomy i j with hi|hi|hi
  · exact ⟨(i,j),Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩,
      (he (i,j) x hx hm).resolve_left hn⟩
  · exact (hn (congrArg c hi)).elim
  exact ⟨(j,i),Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩,
    (he (j,i) x hx hm.symm).resolve_left (Ne.symm hn)⟩

def Cell (I : Set ℝ) (r : ℝ) (J : Finset ℝ) :=
  (∀ x ∈ I, |x| ≤ 2*r ∧ x ∉ J) ∧
    ∀ x ∈ I, ∀ y ∈ I, Icc x y ⊆ I

variable {J : Finset ℝ} {I : Set ℝ}

theorem junctions.ordered (hj : junctions c r J) (hI : Cell I r J) (i j : Fin 4) :
    (∀ x ∈ I, (c i).height x ≤ (c j).height x) ∨
    (∀ x ∈ I, (c j).height x ≤ (c i).height x) := by
  by_cases he : c i = c j
  · left
    rw [he]
    exact fun _ _ => le_rfl
  by_contra hn
  push Not at hn
  obtain ⟨⟨x,hx,h₁⟩,⟨y,hy,h₂⟩⟩ := hn
  let f := fun x => (c i).height x - (c j).height x
  have hc : Continuous f := (c i).continuous_height.sub (c j).continuous_height
  have hp : 0 < f x := sub_pos.mpr h₁
  have hq : f y < 0 := sub_neg.mpr h₂
  have hh (z : ℝ) (hz : z ∈ I) (he' : f z = 0) : False :=
    (hI.1 z hz).2 (hj i j z (hI.1 z hz).1 he (sub_eq_zero.mp he'))
  rcases le_total x y with h|h
  · obtain ⟨z,hz,hz'⟩ := intermediate_value_Icc' h hc.continuousOn
      (show 0 ∈ Icc (f y) (f x) from ⟨hq.le,hp.le⟩)
    exact hh z (hI.2 x hx y hy hz) hz'
  obtain ⟨z,hz,hz'⟩ := intermediate_value_Icc h hc.continuousOn
    (show 0 ∈ Icc (f y) (f x) from ⟨hq.le,hp.le⟩)
  exact hh z (hI.2 y hy x hx hz) hz'

theorem junctions.nested (hj : junctions c r J) (hI : Cell I r J)
    (h : ∀ i, (c i).Good r) (i j : Fin 4) :
    (∀ z : ℂ, z.re ∈ I → |z.im| ≤ 2*r → z ∈ (c i).lower → z ∈ (c j).lower) ∨
    (∀ z : ℂ, z.re ∈ I → |z.im| ≤ 2*r → z ∈ (c j).lower → z ∈ (c i).lower) := by
  have hi (a b : Fin 4) (he : ∀ x ∈ I, (c a).height x ≤ (c b).height x)
      (z : ℂ) (hx : z.re ∈ I) (hy : |z.im| ≤ 2*r) : z ∈ (c a).lower → z ∈ (c b).lower := by
    rw [(h a).iff_height (hI.1 _ hx).1 hy,(h b).iff_height (hI.1 _ hx).1 hy]
    exact fun hz => hz.trans_le (he _ hx)
  exact (hj.ordered hI i j).imp (hi i j) (hi j i)

end Curve

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Pivot
end

/-! All unions and intersections of lower regions inherit a common
slope estimate, even at junctions. In a cell of the partition the
result agrees with a single support. -/

noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Pivot

open Real Set

namespace Curve

inductive Pattern (c : Fin 4 → Curve) : Set ℂ → Prop
  | leaf (i : Fin 4) : Pattern c (c i).lower
  | sup {A B : Set ℂ} : Pattern c A → Pattern c B → Pattern c (A ∪ B)
  | inf {A B : Set ℂ} : Pattern c A → Pattern c B → Pattern c (A ∩ B)

variable {c : Fin 4 → Curve} {J : Finset ℝ} {D : Set ℂ} {z w : ℂ} {I : Set ℝ} {r : ℝ}

theorem Pattern.select (p : Pattern c D) (h : ∀ i, (c i).Good r)
    (hj : junctions c r J) (hI : Cell I r J) :
    ∃ i : Fin 4, ∀ z : ℂ, z.re ∈ I → |z.im| ≤ 2*r → (z ∈ D ↔ z ∈ (c i).lower) := by
  induction p with
  | leaf i => exact ⟨i,fun _ _ _ => Iff.rfl⟩
  | sup _ _ ih ik =>
    obtain ⟨i,hi⟩ := ih
    obtain ⟨j,hj'⟩ := ik
    rcases hj.nested hI h i j with hh|hh
    · refine ⟨j,fun z hx hy => ?_⟩
      rw [mem_union,hi z hx hy,hj' z hx hy]
      exact ⟨fun h => h.elim (hh z hx hy) id,Or.inr⟩
    refine ⟨i,fun z hx hy => ?_⟩
    rw [mem_union,hi z hx hy,hj' z hx hy]
    exact ⟨fun h => h.elim id (hh z hx hy),Or.inl⟩
  | @inf A B _ _ ih ik =>
    obtain ⟨i,hi⟩ := ih
    obtain ⟨j,hj'⟩ := ik
    rcases hj.nested hI h i j with hh|hh
    · refine ⟨i,fun z hx hy => ?_⟩
      rw [mem_inter_iff,hi z hx hy,hj' z hx hy]
      exact and_iff_left_of_imp (hh z hx hy)
    refine ⟨j,fun z hx hy => ?_⟩
    rw [mem_inter_iff,hi z hx hy,hj' z hx hy]
    exact and_iff_right_of_imp (hh z hx hy)

theorem Pattern.distinguish (p : Pattern c D) (hz : z ∈ D) (hw : w ∉ D) :
    ∃ i : Fin 4, z ∈ (c i).lower ∧ w ∉ (c i).lower := by
  induction p with
  | leaf i => exact ⟨i,hz,hw⟩
  | sup _ _ ih ik =>
    rcases hz with he|he
    · exact ih he (fun h => hw (.inl h))
    exact ik he (fun h => hw (.inr h))
  | @inf A B _ _ ih ik =>
    by_cases h : w ∈ A
    · exact ik hz.2 (fun hh => hw ⟨h,hh⟩)
    exact ih hz.1 h

theorem Pattern.slope (p : Pattern c D) (h : ∀ i, (c i).Good r)
    (hz : z ∈ D) (hw : w ∉ D) (hz' : ‖z‖ < 2*r) (hw' : ‖w‖ < 2*r) :
    10^16*(z.im-w.im) ≤ ‖z-w‖ := by
  obtain ⟨i,hi,hj⟩ := p.distinguish hz hw
  change 0 < (c i).q*‖z‖^2 + (c i).p*z.re + (c i).u - z.im at hi
  change ¬ 0 < (c i).q*‖w‖^2 + (c i).p*w.re + (c i).u - w.im at hj
  have hh := mul_le_mul (h i).tilt (Complex.abs_re_le_norm (z-w)) (abs_nonneg _) (by norm_num)
  rw [← abs_mul,Complex.sub_re] at hh
  have hm := mul_le_mul (h i).curvature (abs_norm_sub_norm_le z w) (abs_nonneg _) (by norm_num)
  rw [← abs_mul] at hm
  have hm' := mul_le_mul (abs_le.mp hm).2
    (show ‖z‖+‖w‖ ≤ 4/10^22 by linarith only [hz',hw',(h i).scale.2])
    (by positivity) (by positivity)
  linarith only [hi,le_of_not_gt hj,hm',(abs_le.mp hh).2,norm_nonneg (z-w)]

end Curve

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Pivot
end
