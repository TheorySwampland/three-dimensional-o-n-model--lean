module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Price.Record
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Shoulder.Definition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A radial slit meets either one or two components of the base.
Each component agrees exactly with the open annulus in the strip.
The slit keeps only the four small neighborhoods of its endpoints. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Price

open Set MeasureTheory
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Loop.Probe.Straight.Crown (Localized span)

structure Shape (R r d : ℝ) (b : Prop) (A B T : Set ℂ) : Prop where
  positive : 0 < r
  inner : r ≤ R
  outer : R ≤ 2*r
  width : d ∈ Ioc (0:ℝ) (1/8)
  first : Sweep.Window A
  base : Sweep.Window B
  last : Sweep.Window T
  left : Disjoint A B
  right : Disjoint T B
  extent : ∀ z ∈ A ∪ B, ‖z‖ ≤ 4*r
  start : ∀ z ∈ A, d*r ≤ z.re
  finish : ∀ z ∈ T, z.re ≤ -(d*r)
  section_mem : ∀ z : ℂ, |z.re| < d*r →
    (z ∈ B ↔ R < ‖z‖ ∧ ‖z‖ < R+2*r ∧ (0 < z.im ∨ b))

def tip (t v : ℝ) := Shoulder.box ⟨0,t⟩ (3*v) (5*v)
def patch (R r v : ℝ) :=
  tip R v ∪ tip (-R) v ∪ tip (R+2*r) v ∪ tip (-(R+2*r)) v

def slit (B : Set ℂ) (v : ℝ) := B ∩ {z | |z.re| < v}
def side (B : Set ℂ) (v : ℝ) := (B \ slit B v) ∩ {z | 0 ≤ z.re}
def edge (B : Set ℂ) (R r v : ℝ) :=
  slit B v ∩ {z | ‖z‖ < R+v ∨ R+2*r-v < ‖z‖}
def endset (B : Set ℂ) (R r v : ℝ) :=
  (B \ slit B v) ∩ patch R r v

variable {R r d v t : ℝ} {b : Prop} {A B T : Set ℂ} {z w : ℂ}

theorem window_tip (t v : ℝ) : Sweep.Window (tip t v) := Shoulder.window_box ..

theorem window_endset (hb : Sweep.Window B) (R r v : ℝ) :
    Sweep.Window (endset B R r v) := by
  have hs : Sweep.Window (slit B v) :=
    ⟨hb.measurable.inter (isOpen_lt Complex.continuous_re.abs continuous_const).measurableSet,
      hb.bounded.subset inter_subset_left⟩
  exact (hb.sdiff hs).inter ((((window_tip ..).union (window_tip ..)).union
    (window_tip ..)).union (window_tip ..))

theorem near_tip (hx : |z.re| < 2*v) (h : |‖z‖-t| < 2*v) :
    z ∈ tip t v ∨ z ∈ tip (-t) v := by
  have hu := Complex.abs_im_le_norm z
  have hl := Complex.norm_le_abs_re_add_abs_im z
  obtain ⟨h₁,h₂⟩ := abs_lt.mp h
  rcases le_total 0 z.im with hy | hy
  · rw [abs_of_nonneg hy] at hu hl
    left
    exact ⟨by change |z.re-0| < 3*v; rw [sub_zero]; linarith only [hx,abs_nonneg z.re],
      abs_lt.mpr ⟨by dsimp; linarith only [hl,h₁,hx,abs_nonneg z.re],
        by dsimp; linarith only [hu,h₂,hx,abs_nonneg z.re]⟩⟩
  rw [abs_of_nonpos hy] at hu hl
  right
  exact ⟨by change |z.re-0| < 3*v; rw [sub_zero]; linarith only [hx,abs_nonneg z.re],
    abs_lt.mpr ⟨by dsimp; linarith only [hu,h₂,hx,abs_nonneg z.re],
      by dsimp; linarith only [hl,h₁,hx,abs_nonneg z.re]⟩⟩

namespace Shape

variable (g : Shape R r d b A B T)

include g

theorem apart : Disjoint A T := by
  refine disjoint_left.mpr fun z hz hw => ?_
  linarith only [g.start z hz,g.finish z hw,mul_pos g.width.1 g.positive]

theorem split (hv : v ≤ d*r) :
    ∀ z ∈ A ∪ side B v, ∀ w ∈ T ∪ ((B \ slit B v) \ side B v), v ≤ dist z w := by
  intro z hz w hw
  have h₁ : v ≤ z.re := by
    rcases hz with hz | hz
    · exact hv.trans (g.start z hz)
    have h := le_of_not_gt (fun h => hz.1.2 ⟨hz.1.1,h⟩ : ¬ |z.re| < v)
    rwa [abs_of_nonneg hz.2] at h
  have h₂ : w.re ≤ 0 := by
    rcases hw with hw | hw
    · exact (g.finish w hw).trans (neg_nonpos.mpr (mul_pos g.width.1 g.positive).le)
    exact le_of_not_gt fun h => hw.2 ⟨hw.1,h.le⟩
  rw [dist_eq_norm]
  have ht := (le_abs_self _).trans (Complex.abs_re_le_norm (z-w))
  rw [Complex.sub_re] at ht
  linarith only [ht,h₁,h₂]

private theorem inner_point (hv : 2*v ≤ d*r) (hz : z ∈ slit B v) (hw : dist z w < v) :
    |w.re| < 2*v ∧ |‖z‖ - ‖w‖| < v ∧
      (R < ‖w‖ → ‖w‖ < R+2*r → w ∈ B) := by
  have hx : |z.re| < v := hz.2
  have hr := g.positive
  have hl := mul_le_mul_of_nonneg_right g.width.2 hr.le
  have hp := (abs_nonneg _).trans_lt hx
  rw [dist_eq_norm] at hw
  have he := (Complex.abs_re_le_norm _).trans_lt hw
  rw [Complex.sub_re,abs_lt] at he
  have h₁ : |w.re| < 2*v := abs_lt.mpr (by
    rw [abs_lt] at hx
    constructor <;> linarith only [hx.1,hx.2,he.1,he.2])
  refine ⟨h₁,(abs_norm_sub_norm_le _ _).trans_lt hw,fun h h' =>
    (g.section_mem w (h₁.trans_le hv)).mpr ⟨h,h',?_⟩⟩
  obtain ⟨hn,_,hp'⟩ := (g.section_mem z (by linarith only [hx,hv,hp])).mp hz.1
  rcases hp' with h₀ | h₀
  · have hi := (Complex.abs_im_le_norm _).trans_lt hw
    rw [Complex.sub_im,abs_lt] at hi
    have hu := Complex.norm_le_abs_re_add_abs_im z
    rw [abs_of_pos h₀] at hu
    exact Or.inl (by linarith only [hu,hi.2,hn,g.inner,hx,hv,hl,hr])
  exact Or.inr h₀

theorem middle (hv : 2*v ≤ d*r) :
    ∀ z ∈ slit B v \ edge B R r v, ∀ w ∈ (T ∪ B)ᶜ, v ≤ dist z w := by
  intro z hz w hw
  apply le_of_not_gt
  intro h
  have hn : ¬ (‖z‖ < R+v ∨ R+2*r-v < ‖z‖) := fun h' => hz.2 ⟨hz.1,h'⟩
  obtain ⟨_,he,hi⟩ := g.inner_point hv hz.1 h
  obtain ⟨hl,hu⟩ := abs_lt.mp he
  push Not at hn
  exact hw (.inr (hi (by linarith only [hn.1,hu]) (by linarith only [hn.2,hl])))

theorem boundary (hv : 2*v ≤ d*r) :
    ∀ z ∈ edge B R r v, ∀ w ∈ A ∪ T ∪ ((B \ slit B v) \ endset B R r v),
      v ≤ dist z w := by
  intro z hz w hw
  apply le_of_not_gt
  intro h
  obtain ⟨hx,he,_⟩ := g.inner_point hv hz.1 h
  rcases hw with (ha|ht)|hw
  · exact (hx.trans_le hv).not_ge ((g.start w ha).trans (le_abs_self _))
  · exact (hx.trans_le hv).not_ge (by linarith only [g.finish w ht,neg_le_abs w.re])
  have hx' : |z.re| < v := hz.1.2
  obtain ⟨hl,hu,_⟩ := (g.section_mem z (by linarith only [hx',hv,abs_nonneg z.re])).mp hz.1.1
  obtain ⟨ha,hb⟩ := abs_lt.mp he
  apply hw.2
  refine ⟨hw.1,?_⟩
  rcases hz.2 with h₁ | h₂
  · have hh : |‖w‖-R| < 2*v := abs_lt.mpr (by
      constructor <;> linarith only [ha,hb,h₁,hl])
    exact .inl (.inl (near_tip hx hh))
  have hh : |‖w‖-(R+2*r)| < 2*v := abs_lt.mpr (by
    constructor <;> linarith only [ha,hb,h₂,hu])
  exact (near_tip hx hh).imp_left Or.inr

theorem localized {n : ℕ} {P Q : Set ℂ}
    (hv : 0 < v) (hn : 4*r ≤ 2*span n v)
    (hp : P ⊆ A ∪ B) (hh : ∀ z ∈ P, ∀ w ∈ Q, v ≤ dist z w) :
    Localized n P Q := by
  refine ⟨v,hv,fun _ => 0,?_,hh⟩
  exact fun z hz => ⟨true,by rw [sub_zero]; exact (g.extent z (hp hz)).trans hn⟩

end Shape

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Price
end
