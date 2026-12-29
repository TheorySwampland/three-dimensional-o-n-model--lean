module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Price.Tip
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Shoulder.Pair
import Mathlib.Tactic.Linarith

/-! A half turn suffices at each lower endpoint. The other three
endpoints remain outside the local comparison box. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Price

open Set
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep

def turn (t : ℝ) (z : ℂ) := if t < 0 then -z else z

def Pole (R r t : ℝ) : Prop := |t| = R ∨ |t| = R+2*r

variable {S : Finset Sweep.Site → ℝ} {R r d v t : ℝ} {b : Prop}
    {A B T : Set ℂ} {z : ℂ}

theorem turn_pull (ht : TranslationInvariant S) (t : ℝ) : Rim.Move.Pull S (turn t) := by
  apply Rim.Move.pull_rigid ht
  by_cases h : t < 0
  · rw [show turn t = fun z => -z from funext fun z => ite_eq_left h]
    exact Shoulder.rigid_neg
  rw [show turn t = id from funext fun z => ite_eq_right h]
  exact Rim.Move.rigid_id

theorem turn_re (t : ℝ) (z : ℂ) : |(turn t z).re| = |z.re| := by
  unfold turn
  split <;> simp

theorem turn_im (t : ℝ) (z : ℂ) : |(turn t z).im-t| = |z.im- (|t|)| := by
  by_cases h : t < 0
  · rw [turn,ite_eq_left h,Complex.neg_im,abs_of_neg h,show -z.im-t = -(z.im- -t) by ring,abs_neg]
  rw [turn,ite_eq_right h,abs_of_nonneg (le_of_not_gt h)]

theorem turn_norm (t : ℝ) (z : ℂ) : ‖turn t z‖ = ‖z‖ := by
  unfold turn
  split <;> simp

theorem turn_tip (t v : ℝ) (z : ℂ) : turn t z ∈ tip t v ↔ z ∈ tip |t| v := by
  simp only [tip,Shoulder.box,mem_ofPred_eq,sub_zero,turn_re,turn_im]

namespace Shape

variable (g : Shape R r d b A B T)

include g

theorem radius (ht : Pole R r t) : |t| ∈ Icc r (4*r) := by
  rcases ht with ht|ht <;> constructor <;>
    linarith only [ht,g.inner,g.outer,g.positive]

theorem frame (ht : Pole R r t) (hz : z ∈ room |t| d) :
    |(turn t z).re| < d*r ∧ |(turn t z).im-t| < r ∧
      |‖turn t z‖ - (|t|)| < r ∧ 0 < z.im := by
  have h₀ := g.radius ht
  have h₁ := g.positive.trans_le h₀.1
  have h₂ := mul_le_mul_of_nonneg_left h₀.2 g.width.1.le
  have h₃ := mul_le_mul_of_nonneg_right g.width.2 h₁.le
  change |z.re-0| < d*|t|/128 ∧ |z.im- (|t|)| < 2*(d*|t|/2) at hz
  rw [sub_zero] at hz
  obtain ⟨h₄,h₅⟩ := abs_lt.mp hz.2
  have hy : 0 < z.im := by linarith only [h₄,h₃,h₁]
  rw [turn_re,turn_im,turn_norm]
  refine ⟨by linarith only [h₂,hz.1,mul_pos g.width.1 g.positive],
    by linarith only [hz.2,h₃,h₀.2,g.positive],abs_lt.mpr ⟨?_,?_⟩,hy⟩
  · linarith only [h₄,h₃,h₀.2,g.positive,Complex.im_le_norm z]
  have hh := Complex.norm_le_abs_re_add_abs_im z
  rw [abs_of_pos hy] at hh
  linarith only [h₅,h₃,h₀.2,hz.1,g.positive,hh]

theorem one_tip (ht : Pole R r t) (hv : 1024*v ≤ d*r)
    (hz : z ∈ room |t| d) (h : turn t z ∈ patch R r v) :
    turn t z ∈ tip t v := by
  obtain ⟨_,h₁,_,_⟩ := g.frame ht hz
  have h₂ := mul_le_mul_of_nonneg_right g.width.2 g.positive.le
  have he (u : ℝ) (hu : Pole R r u) (hh : turn t z ∈ tip u v) : turn t z ∈ tip t v := by
    have h₃ : |t| = R ∨ |t| = R+2*r := ht
    have h₄ : |(turn t z).im - u| < 5*v := hh.2
    have h₅ := abs_sub_le t (turn t z).im u
    rw [abs_sub_comm t (turn t z).im] at h₅
    have h₆ := abs_lt.mp (show |t-u| < 2*r from
      by linarith only [h₄,h₁,h₅,h₂,hv,g.positive])
    change |u| = R ∨ |u| = R+2*r at hu
    suffices u = t by rwa [this] at hh
    rcases le_total 0 u with hu' | hu' <;> rcases le_total 0 t with ht' | ht'
    all_goals
      first | rw [abs_of_nonneg hu'] at hu | rw [abs_of_nonpos hu'] at hu
      first | rw [abs_of_nonneg ht'] at h₃ | rw [abs_of_nonpos ht'] at h₃
      rcases hu with hu|hu <;> rcases h₃ with ht|ht <;>
        linarith only [hu,ht,h₆.1,h₆.2,g.inner]
  have hR := g.positive.trans_le g.inner
  have hX : 0 < R+2*r := add_pos hR (mul_pos two_pos g.positive)
  rcases h with ((h|h)|h)|h
  · exact he R (.inl (abs_of_pos hR)) h
  · exact he (-R) (.inl (by rw [abs_neg,abs_of_pos hR])) h
  · exact he (R+2*r) (.inr (abs_of_pos hX)) h
  exact he (-(R+2*r)) (.inr (by rw [abs_neg,abs_of_pos hX])) h

theorem active (ht : Pole R r t) (hv : 1024*v ≤ d*r)
    (h : (B ∩ tip t v).Nonempty) (hz : z ∈ room |t| d) :
    0 < (turn t z).im ∨ b := by
  unfold turn
  split
  next hneg =>
    obtain ⟨w,hw,hh⟩ := h
    change |w.re-0| < 3*v ∧ |w.im-t| < 5*v at hh
    rw [sub_zero] at hh
    have hx : |w.re| < d*r := by linarith only [hh.1,hv,abs_nonneg w.re]
    have hu := (g.radius ht).1
    rw [abs_of_neg hneg] at hu
    refine Or.inr (((g.section_mem w hx).mp hw).2.2.resolve_left ?_)
    linarith only [hu,(abs_lt.mp hh.2).2,hv,
      mul_le_mul_of_nonneg_right g.width.2 g.positive.le,g.positive]
  exact Or.inl (g.frame ht hz).2.2.2

end Shape

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Price
end
