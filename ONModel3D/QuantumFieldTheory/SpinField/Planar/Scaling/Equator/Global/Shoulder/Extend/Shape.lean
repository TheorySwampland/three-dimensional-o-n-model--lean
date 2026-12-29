module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Shoulder.Motion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Replace the graph outside the first two regular margins by a
horizontal cut, preserving the original assignment inside the box.
All larger dyadic shoulders lie entirely on the flat part. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Shoulder

open MeasureTheory Set Filter
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Arm Arm.Slot.Step.Jump

variable {S : Finset Sweep.Site → ℝ} {α K τ w L p : ℝ} {m : Form}
    {c : ℂ} {f g : ℝ → ℝ} {A B X : Set ℂ}

namespace Extend

private theorem side (hk : 0 ≤ K) (ht : 0 < τ) (h : Frame m K τ c w L f)
    (hg : ∀ x, w + τ*L < |x-c.re| → g x = c.im)
    {v r : ℝ} (hr : 2 ≤ r) (hv : |v-c.re| = w*r) :
    Regular m K (L*r) (τ*(L*r)) g v := by
  have hl := h.pos
  have hu : 0 < τ*L := mul_pos ht hl
  have hr' : 0 < r := zero_lt_two.trans_le hr
  refine (Regular.flat m hk (mul_pos hl hr') v c.im).congr (by positivity) ?_
  intro x hx
  refine hg _ ?_
  have ha := abs_sub_le v x c.re
  rw [hv,abs_sub_comm v x] at ha
  have hm := mul_le_mul_of_nonneg_left hr (show 0 ≤ w - τ*L by linarith only [h.width,hu])
  linarith only [ha,hx,h.width,hu,hm]

private theorem frames (hk : 0 ≤ K) (ht : 0 < τ) (h : Frame m K τ c w L f)
    (he : ∀ x, |x-c.re| ≤ w + τ*L → g x = f x)
    (hg : ∀ x, w + τ*L < |x-c.re| → g x = c.im)
    (hb : ∀ x, |g x-c.im| ≤ L) (n : ℕ) :
    Frame m K τ c (w*2^n) (L*2^n) g := by
  have hl := h.pos
  have ho := one_le_pow₀ (one_le_two : (1:ℝ) ≤ 2) (n := n)
  have hu : 0 < τ*L := mul_pos ht hl
  have hw : 0 < w := by linarith only [h.width,hu]
  refine Frame.mk (by positivity) (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right h.width (by positivity))
    (mul_le_mul_of_nonneg_right h.length (by positivity))
    (fun x _ => (hb x).trans (le_mul_of_one_le_right hl.le ho)) ?_ ?_
  all_goals by_cases hn : n = 0
  · rw [hn,pow_zero,mul_one,mul_one]
    refine h.left.congr hu.le (fun x hx => he x ?_)
    exact abs_le.mpr (by constructor <;> linarith only [(abs_le.mp hx).1,(abs_le.mp hx).2,hw])
  · have hr : 2 ≤ (2:ℝ)^n := by
      simpa only [pow_one] using pow_le_pow_right₀ one_le_two (Nat.one_le_iff_ne_zero.mpr hn)
    exact side hk ht h hg hr (by rw [sub_right_comm,sub_self,zero_sub,abs_neg,abs_of_nonneg (by positivity)])
  · rw [hn,pow_zero,mul_one,mul_one]
    refine h.right.congr hu.le (fun x hx => he x ?_)
    exact abs_le.mpr (by constructor <;> linarith only [(abs_le.mp hx).1,(abs_le.mp hx).2,hw])
  have hr : 2 ≤ (2:ℝ)^n := by
    simpa only [pow_one] using pow_le_pow_right₀ one_le_two (Nat.one_le_iff_ne_zero.mpr hn)
  exact side hk ht h hg hr (by rw [add_sub_cancel_left,abs_of_nonneg (by positivity)])

private theorem tests (ht : 0 < τ) (h : Frame m K τ c w L f) (hx : Test τ p c w L f X)
    (he : ∀ x, |x-c.re| ≤ w + τ*L → g x = f x) (n : ℕ) :
    Test τ (p/2^n) c (w*2^n) (L*2^n) g X := by
  refine ⟨hx.window,fun z hz => ?_⟩
  obtain ⟨hw,hh⟩ := hx.thin z hz
  have hu := mul_pos ht h.pos
  rw [he _ (by linarith only [hw,hu]),show p/2^n*(L*2^n) = p*L by
    rw [mul_comm L,← mul_assoc,div_mul_cancel₀ _ (by positivity)]]
  refine ⟨hw.trans ?_,hh⟩
  rw [← mul_assoc,← sub_mul]
  exact le_mul_of_one_le_right (by linarith only [hu,h.width]) (one_le_pow₀ one_le_two)

theorem data (S : Finset Sweep.Site → ℝ) (hk : 0 ≤ K) (ht : 0 < τ)
    (h : Frame m K τ c w L f) (ha : Cut f A) (hx : Test τ p c w L f X) :
    ∃ (g : ℝ → ℝ) (B : Set ℂ), Cut g B ∧ (∀ x, |g x - c.im| ≤ L) ∧
      (∀ z : ℂ, w + τ*L < |z.re-c.re| → (z ∈ B ↔ z.im < c.im)) ∧
      fee S (box c w (2*L)) X A = fee S (box c w (2*L)) X B ∧
      ∀ n : ℕ, Frame m K τ c (w * 2^n) (L * 2^n) g ∧
        Test τ (p / 2^n) c (w * 2^n) (L * 2^n) g X := by
  let g x := if |x-c.re| ≤ w + τ*L then f x else c.im
  let U := {z : ℂ | |z.re-c.re| ≤ w + τ*L}
  let V := {z : ℂ | z.im < c.im}
  let B := U ∩ A ∪ Uᶜ ∩ V
  have hu : MeasurableSet U := (isClosed_le (Complex.continuous_re.sub continuous_const).abs
    continuous_const).measurableSet
  have hv : MeasurableSet V := (isOpen_lt Complex.continuous_im continuous_const).measurableSet
  have hb : Cut g B := by
    refine ⟨(hu.inter ha.measurable).union (hu.compl.inter hv),?_,?_⟩
    · intro z hz
      by_cases hn : |z.re-c.re| ≤ w + τ*L
      · rw [show g z.re = f z.re from ite_eq_left hn] at hz
        exact .inl ⟨hn,ha.below z hz⟩
      rw [show g z.re = c.im from ite_eq_right hn] at hz
      exact .inr ⟨hn,hz⟩
    rintro z (hz|hz)
    · rw [show g z.re = f z.re from ite_eq_left hz.1]
      exact ha.above z hz.2
    rw [show g z.re = c.im from ite_eq_right hz.1]
    exact (show z.im < c.im from hz.2).le
  have hh (x) : |g x-c.im| ≤ L := by
    unfold g
    split
    · exact h.height _ ‹_›
    rw [sub_self,abs_zero]
    exact h.pos.le
  have he (x) (hx : |x-c.re| ≤ w + τ*L) : g x = f x := ite_eq_left hx
  have hg (x) (hx : w + τ*L < |x-c.re|) : g x = c.im := ite_eq_right hx.not_ge
  refine ⟨g,B,hb,hh,?_,?_,fun n => ⟨frames hk ht h he hg hh n,tests ht h hx he n⟩⟩
  · intro z hz
    have hn : z ∉ U := hz.not_ge
    exact ⟨fun ha => ha.elim (fun hs => (hn hs.1).elim) (fun hs => hs.2),fun h' => .inr ⟨hn,h'⟩⟩
  have hi (z : ℂ) (hz : z ∈ box c w (2*L)) : z ∈ U :=
    hz.1.le.trans (le_add_of_nonneg_right (mul_pos ht h.pos).le)
  have hi' : box c w (2*L) ∩ A = box c w (2*L) ∩ B := by
    ext z
    simp only [B,mem_union,mem_inter_iff,mem_compl_iff]
    grind
  have ho : box c w (2*L) \ A = box c w (2*L) \ B := by
    ext z
    simp only [B,mem_union,mem_inter_iff,mem_compl_iff,Set.mem_sdiff]
    grind
  rw [fee,fee,hi',ho]

end Extend
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Shoulder
end
