module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Price.Shape
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Opening.Guard.Frame
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The annular prior changes type at a bounded number of heights.
The bound includes the inner and outer circles, the ends of the tip
boxes, and the sign test for a single arc. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Opening

open Set
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Arm.Opening.Guard (Column)
open Price

def bare (Z : Set ℂ) (u : ℝ) (y : ℂ) : Prop := ∀ z ∈ Z, u ≤ ‖z-y‖

def filled (Z : Set ℂ) (L e u : ℝ) (y : ℂ) : Prop :=
  ∀ x : ℂ, ‖x-y‖ ≤ u → x ∈ Z ∨ x ∈ Column e L

def Crossing (Z : Set ℂ) (L e u : ℝ) : Prop :=
  ∃ H : Finset ℝ, H.card ≤ 13 ∧ ∀ y : ℂ, |y.re| ≤ u →
    bare Z u y ∨ filled Z L e u y ∨ ∃ t ∈ H, |y.im-t| ≤ 2*u

def prior (B : Set ℂ) (R r v w : ℝ) := (B \ slit B w) ∩ patch R r v

theorem window_prior {B : Set ℂ} (hb : Sweep.Window B) (R r v w : ℝ) :
    Sweep.Window (prior B R r v w) := by
  have hs : Sweep.Window (slit B w) :=
    ⟨hb.measurable.inter (isOpen_lt Complex.continuous_re.abs continuous_const).measurableSet,
      hb.bounded.subset inter_subset_left⟩
  exact (hb.sdiff hs).inter ((((window_tip ..).union (window_tip ..)).union
    (window_tip ..)).union (window_tip ..))

variable {R r v u L e d : ℝ} {b : Prop} {A B T : Set ℂ} {x y z : ℂ}

private def poles (R r : ℝ) : Finset ℝ := {R,-R,R+2*r,-(R+2*r)}

private def heights (R r v : ℝ) : Finset ℝ :=
  insert 0 ((poles R r).biUnion fun t => {t,t-5*v,t+5*v})

private theorem size (R r v : ℝ) : (heights R r v).card ≤ 13 := by
  have h : (poles R r).card ≤ 4 := by
    unfold poles
    refine (Finset.card_insert_le ..).trans (Nat.add_le_add_right ?_ 1)
    refine (Finset.card_insert_le ..).trans (Nat.add_le_add_right ?_ 1)
    exact (Finset.card_insert_le ..).trans (Nat.add_le_add_right (Finset.card_singleton _).le 1)
  refine (Finset.card_insert_le ..).trans (Nat.add_le_add_right ?_ 1)
  refine Finset.card_biUnion_le.trans ?_
  refine (Finset.sum_le_sum (g := fun _ => 3) (fun t _ => ?_)).trans ?_
  · refine (Finset.card_insert_le ..).trans (Nat.add_le_add_right ?_ 1)
    exact (Finset.card_insert_le ..).trans (Nat.add_le_add_right (Finset.card_singleton _).le 1)
  simpa using Nat.mul_le_mul_right 3 h

private theorem mem_heights {t : ℝ} (ht : t ∈ poles R r) :
    t ∈ heights R r v ∧ t-5*v ∈ heights R r v ∧ t+5*v ∈ heights R r v := by
  unfold heights
  have hh {s : ℝ} (hs : s ∈ ({t,t-5*v,t+5*v} : Finset ℝ)) :=
    (Finset.mem_insert.mpr (Or.inr (Finset.mem_biUnion.mpr
      ⟨t,ht,hs⟩ : s ∈ (poles R r).biUnion fun t => {t,t-5*v,t+5*v})) : s ∈ heights R r v)
  exact ⟨hh (by simp),hh (by simp),hh (by simp)⟩

private theorem radial (hy : |y.re| ≤ u) (hx : ‖x-y‖ ≤ u) :
    |‖x‖ - (|y.im|)| ≤ 2*u := by
  have ha := abs_le.mp ((abs_norm_sub_norm_le _ _).trans hx)
  have hb := Complex.norm_le_abs_re_add_abs_im y
  have hc := Complex.abs_im_le_norm y
  exact abs_le.mpr (by constructor <;> linarith only [ha.1,ha.2,hb,hc,hy,abs_nonneg y.re])

private theorem preserve {a b t c : ℝ} (ht : c < |t-b|) (h₁ : |a-t| ≤ c) (h₂ : a < b) :
    t + c < b := by
  rcases lt_abs.mp ht with h|h
  · linarith only [h,h₂,(abs_le.mp h₁).1]
  linarith only [h]

private theorem preserve' {a b t c : ℝ} (ht : c < |t-b|) (h₁ : |a-t| ≤ c) (h₂ : b < a) :
    b < t - c := by
  rcases lt_abs.mp ht with h|h
  · linarith only [h]
  linarith only [h,h₂,(abs_le.mp h₁).2]

theorem crossing (g : Shape R r d b A B T) (hL : L = 4*r)
    (hv : 1024*v ≤ d*r) (hu : u ≤ v) : Crossing (prior B R r v (e*L)) L e u := by
  refine ⟨heights R r v,size ..,fun y hy => ?_⟩
  by_cases hb : bare (prior B R r v (e*L)) u y
  · exact .inl hb
  right
  by_cases hh : ∃ t ∈ heights R r v, |y.im-t| ≤ 2*u
  · exact .inr hh
  left
  unfold bare at hb
  push Not at hb hh
  obtain ⟨z,hz,hzy⟩ := hb
  have h₀ := g.extent z (.inr hz.1.1)
  have hp := (norm_nonneg _).trans_lt hzy
  have hr := mul_le_mul_of_nonneg_right g.width.2 g.positive.le
  have hsmall {x : ℂ} (hx : ‖x-y‖ ≤ u) : |x.re| ≤ 2*u ∧ |x.im-y.im| ≤ 2*u := by
    have hr := (Complex.abs_re_le_norm _).trans hx
    have hi := (Complex.abs_im_le_norm _).trans hx
    rw [Complex.sub_re,abs_le] at hr
    rw [Complex.sub_im] at hi
    exact ⟨abs_le.mpr (by rw [abs_le] at hy
                          constructor <;> linarith only [hr.1,hr.2,hy.1,hy.2]),
      by linarith only [hi,hp]⟩
  have hlarge : 2*u < d*r := by linarith only [hv,hu,hp]
  obtain ⟨hn,hm,hb⟩ := (g.section_mem z ((hsmall hzy.le).1.trans_lt hlarge)).mp hz.1.1
  intro x hxy
  have hi := hsmall hxy
  have hj := (hsmall hzy.le).2
  by_cases he : |x.re| < e*L
  · right
    have h₁ := norm_sub_norm_le x y
    have h₂ := norm_sub_norm_le y z
    rw [norm_sub_rev] at h₂
    exact ⟨he.le,(Complex.abs_im_le_norm x).trans
      (by linarith only [hL,h₁,h₂,h₀,hxy,hzy,hv,hu,hr,g.positive])⟩
  left
  have height {t : ℝ} (ht : t ∈ poles R r) (hn : -t ∈ poles R r) :
      2*u < |(|y.im|)-t| := by
    rcases le_total 0 y.im with hy|hy
    · rw [abs_of_nonneg hy]
      exact hh _ (mem_heights ht).1
    rw [abs_of_nonpos hy,show -y.im-t = -(y.im- -t) by ring,abs_neg]
    exact hh _ (mem_heights hn).1
  have hl := preserve' (height (t := R) (by simp [poles]) (by simp [poles]))
    (radial hy hzy.le) hn
  have hh' := preserve (height (t := R+2*r) (by simp [poles]) (by simp [poles]))
    (radial hy hzy.le) hm
  obtain ⟨hx₁,hx₂⟩ := abs_le.mp (radial hy hxy)
  refine ⟨⟨(g.section_mem x (hi.1.trans_lt hlarge)).mpr
    ⟨by linarith only [hl,hx₁],by linarith only [hh',hx₂],?_⟩,fun h => he h.2⟩,?_⟩
  · exact hb.imp_left fun h => by
      have h₁ := preserve' (hh 0 (by simp [heights])) hj h
      linarith only [h₁,(abs_le.mp hi.2).1]
  have one {t : ℝ} (ht : t ∈ poles R r) (hz : z ∈ tip t v) : x ∈ tip t v := by
    have h : |z.im-t| < 5*v := hz.2
    have hl := preserve' (hh _ (mem_heights ht).2.1) hj
      (by linarith only [(abs_lt.mp h).1])
    have hu' := preserve (hh _ (mem_heights ht).2.2) hj
      (by linarith only [(abs_lt.mp h).2])
    refine ⟨?_,?_⟩
    · change |x.re-0| < 3*v
      rw [sub_zero]
      linarith only [hi.1,hu,hp]
    change |x.im-t| < 5*v
    exact abs_lt.mpr ⟨by linarith only [hl,(abs_le.mp hi.2).1],
      by linarith only [hu',(abs_le.mp hi.2).2]⟩
  rcases hz.2 with ((h|h)|h)|h
  · exact .inl (.inl (.inl (one (by simp [poles]) h)))
  · exact .inl (.inl (.inr (one (by simp [poles]) h)))
  · exact .inl (.inr (one (by simp [poles]) h))
  exact .inr (one (by simp [poles]) h)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Opening
end
