module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Trace.Prediction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Push
public import UniqueCFT.Lattice.Report.Law

/-! A logarithmic difference charged under the longer
record. Only the short conditional probabilities need a common
lower bound, and only on values attained under the longer record. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield

open Finset
open UniqueCFT.Report (Law)
open Real (log)
open scoped Classical

variable {a b c : ℝ}

private theorem scaled_log (ha : 0 < a) (hb : 0 < b) :
    a * (log b - log a) ≤ b-a := by
  have h := Real.log_le_sub_one_of_pos (div_pos hb ha)
  rw [Real.log_div hb.ne' ha.ne'] at h
  exact (mul_le_mul_of_nonneg_left h ha.le).trans_eq
    (by rw [mul_sub,mul_div_cancel₀ _ ha.ne',mul_one])

private theorem charge (hc : 0 < c) (ha : a ∈ Set.Icc (0:ℝ) 1) (hb : 0 < a → c ≤ b) :
    a * |log a - log b| ≤ (1+|log c|)*|a-b| := by
  rcases ha.1.eq_or_lt with h|h
  · rw [← h,zero_mul]
    exact mul_nonneg (add_nonneg zero_le_one (abs_nonneg _)) (abs_nonneg _)
  have hb' := hc.trans_le (hb h)
  rcases le_total a b with he|he
  · rw [abs_of_nonpos (sub_nonpos.mpr (Real.log_le_log h he)),neg_sub,
      abs_of_nonpos (sub_nonpos.mpr he),neg_sub]
    exact (scaled_log h hb').trans
      (le_mul_of_one_le_left (sub_nonneg.mpr he) (le_add_of_nonneg_right (abs_nonneg _)))
  rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hb' he)),abs_of_nonneg (sub_nonneg.mpr he)]
  have hl : log a - log b ≤ |log c| := by
    have hu := sub_le_sub (Real.log_nonpos h.le ha.2) (Real.log_le_log hc (hb h))
    exact hu.trans (by rw [zero_sub]; exact neg_le_abs _)
  linarith only [scaled_log hb' h,mul_le_mul_of_nonneg_right hl (sub_nonneg.mpr he)]

variable {X Y Z A : Type} [Fintype X] (p : Law X) (f : X → Y) (a : X → A)

theorem key_pos (x : X) : 0 < Trace.mass univ p.mass f (f x) :=
  Trace.mass_positive (fun w _ => p.positive w) (mem_image_of_mem _ (mem_univ _))

theorem key_le (x : X) : Trace.mass univ p.mass f (f x) ≤ 1 :=
  (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun w _ _ =>
    (p.positive w).le).trans_eq p.total


theorem key_mono {Z : Type} (g : X → Z) (y : Y) (z : Z)
    (h : ∀ x, f x = y → g x = z) :
    Trace.mass univ p.mass f y ≤ Trace.mass univ p.mass g z := by
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun w _ _ => (p.positive w).le)
  intro w hw
  exact mem_filter.mpr ⟨mem_univ _,h w (mem_filter.mp hw).2⟩

theorem key_in {y : Y} (h : 0 < Trace.mass univ p.mass f y) : ∃ w, f w = y := by
  by_contra! hn
  rw [Trace.mass,filter_eq_empty_iff.mpr (fun w _ => hn w),sum_empty] at h
  exact lt_irrefl _ h

theorem prior (x : X) (b : A) :
    Trace.conditional univ p.mass f a (f x) b ∈ Set.Icc (0:ℝ) 1 := by
  have h := key_pos p f x
  refine ⟨div_nonneg (sum_nonneg fun w _ => (p.positive w).le) h.le,?_⟩
  rw [Trace.conditional,div_le_iff₀ h,one_mul]
  exact key_mono p _ _ _ _ fun _ he => congrArg Prod.fst he

theorem realized (x : X) (b : A) (h : 0 < Trace.conditional univ p.mass f a (f x) b) :
    ∃ w, f w = f x ∧ a w = b := by
  have hu := mul_pos (key_pos p f x) h
  rw [Trace.mass_times (fun w _ => p.positive w) (mem_image_of_mem f (mem_univ x))] at hu
  obtain ⟨w,hw⟩ := key_in p _ hu
  exact ⟨w,congrArg Prod.fst hw,congrArg Prod.snd hw⟩

variable [Fintype A] (g : Y → Z)

theorem log_cost (hc : 0 < c)
    (h : ∀ x, c ≤ Trace.mass univ p.mass (Trace.joint (g ∘ f) a) (g (f x),a x)) :
    p.mean (fun x => |log (Trace.conditional univ p.mass f a (f x) (a x)) -
      log (Trace.conditional univ p.mass (g ∘ f) a (g (f x)) (a x))|) ≤
    (1+|log c|) * Trace.cost univ p.mass f a g := by
  let H (w : Y × A) := |log (Trace.conditional univ p.mass f a w.1 w.2) -
    log (Trace.conditional univ p.mass (g ∘ f) a (g w.1) w.2)|
  refine (Trace.condition_mean (fun x _ => p.positive x) f a H).symm.trans_le ?_
  rw [Trace.cost,mul_sum]
  refine sum_le_sum fun x _ => ?_
  rw [mul_left_comm,mul_sum _ _ (1+|log c|)]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun b _ =>
    charge (b := Trace.conditional univ p.mass (g ∘ f) a (g (f x)) b) hc (prior p f a x b) (fun hb => ?_)) (p.positive _).le
  obtain ⟨w,hw,rfl⟩ := realized p f a x b hb
  rw [← hw,Trace.conditional]
  exact (h w).trans (le_div_iff₀ (key_pos p (g ∘ f) w) |>.mpr
    (mul_le_of_le_one_right (hc.le.trans (h w)) (key_le p (g ∘ f) w)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield
end
