module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A compact time band fits in a chain of adjacent doubling windows.
Only the last window can extend beyond the band. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Straight.Side.Sector

open Filter MeasureTheory Set Real
open scoped Topology

private theorem chain (f : ℝ → ℝ) (a L B : ℝ) (hL : 0 < L)
    (h : ∀ x, IntegrableOn f (Icc x (x+L))) (m : ℕ)
    (hh : ∀ x, a ≤ x → x+L ≤ a + m*L → (∫ s in Icc x (x+L), f s) ≤ B) :
    IntegrableOn f (Icc a (a + m*L)) ∧ (∫ s in Icc a (a + m*L), f s) ≤ m*B := by
  induction m with
  | zero => simp
  | succ m ih =>
    have he : a + (↑(m+1:ℕ):ℝ)*L = a + m*L + L := by push_cast; ring
    rw [he] at hh ⊢
    have hp : a ≤ a + m*L := le_add_of_nonneg_right (by positivity)
    have hq : a + m*L ≤ a + m*L + L := le_add_of_nonneg_right hL.le
    obtain ⟨hi,hu⟩ := ih (fun x hx hl => hh x hx (hl.trans hq))
    have hj := h (a + m*L)
    have hi' := (intervalIntegrable_iff_integrableOn_Icc_of_le hp).mpr hi
    have hj' := (intervalIntegrable_iff_integrableOn_Icc_of_le hq).mpr hj
    refine ⟨(intervalIntegrable_iff_integrableOn_Icc_of_le (hp.trans hq)).mp
      (hi'.trans hj'),?_⟩
    have heq := intervalIntegral.integral_add_adjacent_intervals hi' hj'
    rw [intervalIntegral.integral_of_le hp,intervalIntegral.integral_of_le hq,
      intervalIntegral.integral_of_le (hp.trans hq)] at heq
    simp only [← integral_Icc_eq_integral_Ioc] at heq
    rw [← heq,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    exact add_le_add hu (hh _ hp le_rfl)

theorem cover (k : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (f g : ℝ → ℝ) (C : ℝ),
      (∀ s,0 ≤ f s) → (∀ s,0 ≤ g s) → 0 ≤ C →
      (∀ x, IntegrableOn f (Icc x (x+log 2)) ∧ (∫ s in Icc x (x+log 2), f s) ≤
        C + ∫ s in Icc x (x+log 2), g s) →
      ∀ t : ℝ, IntegrableOn g (Icc (t-(k+1:ℝ)) (t+(k+1:ℝ))) →
        (∫ s in Icc (t-k) (t+k), f s) ≤
          A*(C + ∫ s in Icc (t-(k+1:ℝ)) (t+(k+1:ℝ)), g s) := by
  let m := ⌊2*(k:ℝ)/log 2⌋₊ + 1
  have hl : 0 < log 2 := log_pos (by norm_num)
  have hu : log 2 ≤ 1 := by linarith only [log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]
  have hm : 2*(k:ℝ) ≤ m*log 2 ∧ (m:ℝ)*log 2 ≤ 2*k+1 := by
    unfold m
    rw [Nat.cast_add,Nat.cast_one]
    have h₁ := (div_lt_iff₀ hl).mp (Nat.lt_floor_add_one (2*(k:ℝ)/log 2))
    have h₂ := (le_div_iff₀ hl).mp (Nat.floor_le (by positivity : 0 ≤ 2*(k:ℝ)/log 2))
    exact ⟨h₁.le,by linarith only [h₂,hu]⟩
  refine ⟨m,Nat.cast_nonneg _,?_⟩
  intro f g C hf hg _ h t hi
  obtain ⟨hJ,hb⟩ := chain f (t-k) (log 2) (C + ∫ s in Icc (t-(k+1:ℝ)) (t+(k+1:ℝ)), g s)
    hl (fun x => (h x).1) m fun x hx hx' =>
      (h x).2.trans (add_le_add le_rfl (setIntegral_mono_set hi
        (.of_forall hg) (.of_forall fun _ hmem => Icc_subset_Icc (by linarith only [hx])
          (by linarith only [hx',hm.2]) hmem)))
  exact (setIntegral_mono_set hJ (.of_forall hf)
    (.of_forall fun _ hmem => Icc_subset_Icc le_rfl (by linarith only [hm.1]) hmem)).trans hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Straight.Side.Sector
end
