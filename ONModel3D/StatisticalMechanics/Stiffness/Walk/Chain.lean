module

import Mathlib.Probability.Kernel.Composition.MeasureComp
public import Mathlib.Probability.Kernel.Composition.Comp
public import Mathlib.Probability.Kernel.Basic
public import Mathlib.MeasureTheory.Integral.MeanInequalities

/-! Paths of a kernel which are stopped when they leave a set. The expected number
of visits before the stop is a kernel, and two stopping sets are compared by
the first exit of the smaller one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Walk

open MeasureTheory ProbabilityTheory
open scoped ENNReal

variable {Z : Type*} [MeasurableSpace Z] {P Q : Kernel Z Z} {A A' : Set Z} {F G : Z → ℝ≥0∞} {z : Z}

/-- The mean of a function under a kernel. -/
def act (κ : Kernel Z Z) (F : Z → ℝ≥0∞) (z : Z) : ℝ≥0∞ := ∫⁻ w, F w ∂κ z

theorem measurable_act (κ : Kernel Z Z) (hF : Measurable F) : Measurable (act κ F) :=
  hF.lintegral_kernel

theorem act_mono (κ : Kernel Z Z) (h : ∀ w, F w ≤ G w) (z : Z) : act κ F z ≤ act κ G z :=
  lintegral_mono h

theorem act_add (κ : Kernel Z Z) (hF : Measurable F) (G : Z → ℝ≥0∞) (z : Z) :
    act κ (fun w => F w + G w) z = act κ F z + act κ G z := lintegral_add_left hF G

theorem act_const_mul (κ : Kernel Z Z) (c : ℝ≥0∞) (hF : Measurable F) (z : Z) :
    act κ (fun w => c * F w) z = c * act κ F z := lintegral_const_mul c hF

theorem act_comp (κ η : Kernel Z Z) (hF : Measurable F) (z : Z) :
    act (κ ∘ₖ η) F z = act η (act κ F) z := Kernel.lintegral_comp κ η z hF

theorem act_restrict (P : Kernel Z Z) (hA : MeasurableSet A) (F : Z → ℝ≥0∞) (z : Z) :
    act (P.restrict hA) F z = act P (A.indicator F) z := by
  rw [act, act, Kernel.restrict_apply, lintegral_indicator hA]

/-- The iterates of a kernel. -/
def iter (Q : Kernel Z Z) : ℕ → Kernel Z Z
  | 0 => Kernel.id
  | n + 1 => iter Q n ∘ₖ Q

theorem act_iter_zero (Q : Kernel Z Z) (hF : Measurable F) (z : Z) : act (iter Q 0) F z = F z :=
  Kernel.lintegral_id' hF z

theorem act_iter_succ (Q : Kernel Z Z) (n : ℕ) (hF : Measurable F) (z : Z) :
    act (iter Q (n + 1)) F z = act Q (act (iter Q n) F) z := act_comp _ _ hF z

theorem act_iter_succ' (Q : Kernel Z Z) (n : ℕ) (hF : Measurable F) (z : Z) :
    act (iter Q (n + 1)) F z = act (iter Q n) (act Q F) z := by
  induction n generalizing z with
  | zero =>
    have h : act (iter Q 0) F = F := funext (act_iter_zero Q hF)
    rw [act_iter_succ Q 0 hF, h, act_iter_zero Q (measurable_act Q hF)]
  | succ n ih =>
    rw [act_iter_succ Q (n + 1) hF, funext ih, act_iter_succ Q n (measurable_act Q hF)]

/-- The expected number of visits. -/
def green (Q : Kernel Z Z) : Kernel Z Z := Kernel.sum (iter Q)

theorem act_green (Q : Kernel Z Z) (F : Z → ℝ≥0∞) (z : Z) :
    act (green Q) F z = ∑' n, act (iter Q n) F z := by
  rw [act, green, Kernel.sum_apply, lintegral_sum_measure]
  rfl

theorem act_green_eq (Q : Kernel Z Z) (hF : Measurable F) (z : Z) :
    act (green Q) F z = F z + act Q (act (green Q) F) z := by
  rw [act_green, tsum_eq_zero_add' CompleteLattice.summable, act_iter_zero Q hF]
  refine congrArg (F z + ·) ?_
  simp only [act_iter_succ Q _ hF]
  have h : act (green Q) F = fun w => ∑' n, act (iter Q n) F w := funext (act_green Q F)
  rw [h]
  exact (lintegral_tsum fun n => (measurable_act _ hF).aemeasurable).symm

theorem sum_iter_le (Q : Kernel Z Z) (F : Z → ℝ≥0∞) (n : ℕ) (z : Z) :
    ∑ k ∈ Finset.range n, act (iter Q k) F z ≤ act (green Q) F z := by
  rw [act_green]
  exact sum_le_tsum _

theorem act_green_le {b : ℝ≥0∞} (h : ∀ n, ∑ k ∈ Finset.range n, act (iter Q k) F z ≤ b) :
    act (green Q) F z ≤ b := by
  rw [act_green, ENNReal.tsum_eq_iSup_nat]
  exact iSup_le h

/-- A function which dominates its own step bounds the expected sum. -/
theorem green_le_of_super (hF : Measurable F) (hG : Measurable G) (S : Set Z)
    (hS : ∀ z ∈ S, F z + act Q G z ≤ G z)
    (hQ : ∀ z ∈ S, ∀ H K : Z → ℝ≥0∞, Measurable H → Measurable K → (∀ w ∈ S, H w ≤ K w) →
      act Q H z ≤ act Q K z) (hz : z ∈ S) : act (green Q) F z ≤ G z := by
  have h (n : ℕ) : ∀ z ∈ S, ∑ k ∈ Finset.range n, act (iter Q k) F z + act (iter Q n) G z ≤
      G z := by
    induction n with
    | zero =>
      intro z _
      rw [Finset.sum_range_zero, zero_add, act_iter_zero Q hG]
    | succ n ih =>
      intro z hz
      have hm (k : ℕ) : Measurable (act (iter Q k) F) := measurable_act _ hF
      have h1 := hQ z hz (fun w => ∑ k ∈ Finset.range n, act (iter Q k) F w + act (iter Q n) G w) G
        ((Finset.measurable_fun_sum _ fun k _ => hm k).add (measurable_act _ hG)) hG ih
      rw [act_add Q (Finset.measurable_fun_sum _ fun k _ => hm k)] at h1
      have h2 : act Q (fun w => ∑ k ∈ Finset.range n, act (iter Q k) F w) z =
          ∑ k ∈ Finset.range n, act (iter Q (k + 1)) F z := by
        rw [act, lintegral_finsetSum _ fun k _ => hm k]
        exact Finset.sum_congr rfl fun k _ => (act_iter_succ Q k hF z).symm
      rw [Finset.sum_range_succ', act_iter_zero Q hF, act_iter_succ Q n hG, ← h2, add_right_comm,
        add_comm _ (F z)]
      exact (add_le_add_right h1 (F z)).trans (hS z hz)
  exact act_green_le fun n => le_self_add.trans (h n z hz)

/-- The first exit from the smaller set splits the paths of the larger one. -/
theorem act_green_split (P : Kernel Z Z) (hA : MeasurableSet A) (hA' : MeasurableSet A')
    (h : A ⊆ A') (hF : Measurable F) (z : Z) :
    act (green (P.restrict hA')) F z = act (green (P.restrict hA)) (fun w => F w +
      act P ((A' \ A).indicator (act (green (P.restrict hA')) F)) w) z := by
  set G := act (green (P.restrict hA')) F with hG
  set Y := fun w => F w + act P ((A' \ A).indicator G) w with hY
  have hGm : Measurable G := measurable_act _ hF
  have hD : Measurable (act P ((A' \ A).indicator G)) :=
    measurable_act P (hGm.indicator (hA'.diff hA))
  have hYm : Measurable Y := hF.add hD
  have hsplit (H : Z → ℝ≥0∞) (hH : Measurable H) (w : Z) : act (P.restrict hA') H w =
      act (P.restrict hA) H w + act P ((A' \ A).indicator H) w := by
    rw [act_restrict, act_restrict, ← act_add P (hH.indicator hA)]
    refine congrArg (fun K => act P K w) (funext fun v => ?_)
    by_cases h1 : v ∈ A
    · simp [h1, h h1]
    · by_cases h2 : v ∈ A' <;> simp [h1, h2]
  have hrec (w : Z) : G w = Y w + act (P.restrict hA) G w := by
    rw [hG, act_green_eq _ hF, ← hG, hsplit G hGm, hY]
    ring
  refine le_antisymm ?_ ?_
  · refine act_green_le fun n => ?_
    have hle (n : ℕ) (w : Z) : ∑ k ∈ Finset.range n, act (iter (P.restrict hA') k) F w ≤
        act (green (P.restrict hA)) Y w := by
      induction n generalizing w with
      | zero => simp
      | succ n ih =>
        have hm (k : ℕ) : Measurable (act (iter (P.restrict hA') k) F) := measurable_act _ hF
        have hs : ∑ k ∈ Finset.range n, act (iter (P.restrict hA') (k + 1)) F w =
            act (P.restrict hA') (fun v => ∑ k ∈ Finset.range n,
              act (iter (P.restrict hA') k) F v) w := by
          rw [act, lintegral_finsetSum _ fun k _ => hm k]
          exact Finset.sum_congr rfl fun k _ => act_iter_succ _ k hF w
        rw [Finset.sum_range_succ', act_iter_zero _ hF, hs,
          hsplit _ (Finset.measurable_fun_sum _ fun k _ => hm k), act_green_eq _ hYm]
        have h1 := act_mono (P.restrict hA) ih w
        have h2 : act P ((A' \ A).indicator fun v => ∑ k ∈ Finset.range n,
            act (iter (P.restrict hA') k) F v) w ≤ act P ((A' \ A).indicator G) w :=
          act_mono P (fun v => Set.indicator_le_indicator (sum_iter_le _ F n v)) w
        calc _ ≤ act (P.restrict hA) (act (green (P.restrict hA)) Y) w +
              act P ((A' \ A).indicator G) w + F w := by gcongr
          _ = _ := by rw [hY]; ring
    exact hle n z
  · refine act_green_le fun n => ?_
    have hle (n : ℕ) (w : Z) : ∑ k ∈ Finset.range n, act (iter (P.restrict hA) k) Y w ≤ G w := by
      induction n generalizing w with
      | zero => simp
      | succ n ih =>
        have hm (k : ℕ) : Measurable (act (iter (P.restrict hA) k) Y) := measurable_act _ hYm
        have hs : ∑ k ∈ Finset.range n, act (iter (P.restrict hA) (k + 1)) Y w =
            act (P.restrict hA) (fun v => ∑ k ∈ Finset.range n,
              act (iter (P.restrict hA) k) Y v) w := by
          rw [act, lintegral_finsetSum _ fun k _ => hm k]
          exact Finset.sum_congr rfl fun k _ => act_iter_succ _ k hYm w
        rw [Finset.sum_range_succ', act_iter_zero _ hYm, hs, hrec w, add_comm]
        exact add_le_add_right (act_mono _ ih w) _
    exact hle n z

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Walk
end
