module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Straight.Side.Sector.Cover
import Mathlib.Tactic.Linarith

/-! Clip each doubling window to a compact band before bounding its price.
The terminal window is translated left when necessary. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Straight.Side.Sector

open Filter MeasureTheory Set Real
open scoped Topology

theorem cover_same (k : ℕ) (hk : 1 ≤ k) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (f g : ℝ → ℝ) (C : ℝ),
      (∀ s,0 ≤ f s) → (∀ s,0 ≤ g s) → 0 ≤ C →
      (∀ x, IntegrableOn f (Icc x (x+log 2)) ∧ (∫ s in Icc x (x+log 2), f s) ≤
        C + ∫ s in Icc x (x+log 2), g s) →
      ∀ t : ℝ, IntegrableOn g (Icc (t-k) (t+k)) →
        (∫ s in Icc (t-k) (t+k), f s) ≤
          A*(C + ∫ s in Icc (t-k) (t+k), g s) := by
  obtain ⟨A,hA,h⟩ := cover k
  refine ⟨A,hA,?_⟩
  intro f g C hf hg hC hw t hi
  let J := Icc (t-k) (t+k)
  let B := C + ∫ s in J, g s
  have hJ : MeasurableSet J := measurableSet_Icc
  have hb : 0 ≤ B := add_nonneg hC (integral_nonneg hg)
  have hu (x : ℝ) : IntegrableOn (J.indicator f) (Icc x (x+log 2)) ∧
      (∫ s in Icc x (x+log 2), J.indicator f s) ≤ B + ∫ _ in Icc x (x+log 2), (0:ℝ) := by
    refine ⟨(hw x).1.indicator hJ,?_⟩
    have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
    have hl : log 2 ≤ 1 := by linarith only [log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]
    let y := max (t-k) (min x (t+k-log 2))
    have hu : t-k ≤ t+k-log 2 := by linarith only [hl,hk']
    have hy : Icc y (y+log 2) ⊆ J := by
      have hm : y ≤ t+k-log 2 := max_le hu (min_le_right _ _)
      exact Icc_subset_Icc (le_max_left _ _) (by linarith only [hm])
    have hc : Icc x (x+log 2) ∩ J ⊆ Icc y (y+log 2) := by
      intro s hs
      refine ⟨max_le hs.2.1 ((min_le_left ..).trans hs.1.1),?_⟩
      have hm : min x (t+k-log 2) ≤ y := le_max_right _ _
      rcases min_choice x (t+k-log 2) with hh|hh
      · rw [hh] at hm
        linarith only [hs.1.2,hm]
      rw [hh] at hm
      linarith only [hs.2.2,hm]
    rw [setIntegral_indicator hJ,integral_zero,add_zero]
    exact (setIntegral_mono_set (hw y).1 (.of_forall hf)
      (.of_forall fun _ hs => hc hs)).trans ((hw y).2.trans
        (add_le_add le_rfl (setIntegral_mono_set hi (.of_forall hg)
          (.of_forall fun _ hs => hy hs))))
  have H := h (J.indicator f) (fun _ => 0) B (fun _ => indicator_nonneg (fun s _ => hf s) _)
    (fun _ => le_rfl) hb hu t integrableOn_zero
  rw [integral_zero,add_zero] at H
  exact (setIntegral_congr_fun hJ (show EqOn f (J.indicator f) J from
    fun _ hs => (indicator_of_mem hs f).symm)).le.trans H

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Straight.Side.Sector
end
