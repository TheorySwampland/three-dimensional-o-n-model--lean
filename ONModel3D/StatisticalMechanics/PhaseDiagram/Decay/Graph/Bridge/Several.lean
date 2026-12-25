module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Graph.Bridge.Chain
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Cut.Mixture
public import Mathlib.MeasureTheory.Constructions.Pi

/-! The times of several bridges before the weight of the vacuum. They are independent,
and only their total is bounded by the squared radii. The composition of the chain
operators reads the squared radii left by all bridges, traceaxis/active.md (4). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Graph.Bridge

open MeasureTheory Set
open scoped ENNReal
open QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain
open QuantumFieldTheory.SpinField.NonGaussian

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] (g : Bridge.Graph I E)
  {F : Reading I} {q : I → ℝ}

/-- The composition of `k` chain operators. -/
def joint : (k : ℕ) → (Fin k → I → ℝ) → (Fin k → I → ℝ) → Reading I → Reading I
  | 0, _, _, F => F
  | k + 1, f, h, F => act (mix g (f 0) (h 0)) (joint k (Fin.tail f) (Fin.tail h) F)

/-- The independent times of `k` bridges. -/
def free {k : ℕ} (f h : Fin k → I → ℝ) : Measure (Fin k → I → ℝ) :=
  Measure.pi fun l => raw g (f l) (h l)

instance {k : ℕ} (f h : Fin k → I → ℝ) : IsFiniteMeasure (free g f h) :=
  inferInstanceAs (IsFiniteMeasure (Measure.pi fun l => raw g (f l) (h l)))

omit [Fintype I] [Fintype E] [DecidableEq I] in
/-- The total time of all bridges. -/
def total {k : ℕ} (T : Fin k → I → ℝ) : I → ℝ := ∑ l, T l

theorem measurable_joint (k : ℕ) (f h : Fin k → I → ℝ) (hF : Measurable F) :
    Measurable (joint g k f h F) := by
  induction k with
  | zero => exact hF
  | succ k ih => exact measurable_act _ (ih _ _)

theorem joint_congr {H : Reading I} (k : ℕ) (f h : Fin k → I → ℝ) (hq : 0 ≤ q)
    (hm : ∀ r, 0 ≤ r → r ≤ q → F r = H r) : joint g k f h F q = joint g k f h H q := by
  induction k generalizing q with
  | zero => exact hm q hq le_rfl
  | succ k ih => exact Marks.congr _ hq fun r hr hl => ih _ _ hr fun s hs ht => hm s hs (ht.trans hl)

theorem joint_scale (k : ℕ) (f h : Fin k → I → ℝ) (hF : Measurable F) (c : ℝ≥0∞) :
    joint g k f h (fun r => c * F r) = fun r => c * joint g k f h F r := by
  induction k with
  | zero => rfl
  | succ k ih =>
    funext q
    rw [joint, ih, act_scale _ (measurable_joint g k _ _ hF)]
    rfl

theorem joint_blend {V : Type} [NormedAddCommGroup V] [MeasurableSpace V] [BorelSpace V]
    (μ : Measure (I → V)) [SFinite μ] {φ : (I → V) → ℝ≥0∞} (hφ : Measurable φ) (hF : Measurable F)
    (k : ℕ) (f h : Fin k → I → ℝ) :
    joint g k f h (Duration.Cut.blend μ φ F) = Duration.Cut.blend μ φ (joint g k f h F) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [joint, ih, Duration.Cut.act_blend μ _ hφ (measurable_joint g k _ _ hF)]
    rfl

omit [Fintype I] [Fintype E] [DecidableEq I] in
theorem measurable_total (k : ℕ) : Measurable (total (I := I) (k := k)) :=
  Finset.measurable_fun_sum _ fun l _ => measurable_pi_apply l

omit [Fintype I] [Fintype E] [DecidableEq I] in
theorem total_cons {k : ℕ} (t : I → ℝ) (T : Fin k → I → ℝ) :
    total (Fin.cons t T : Fin (k + 1) → I → ℝ) = t + total T := by
  simp [total, Fin.sum_univ_succ]

omit [Fintype I] [Fintype E] [DecidableEq I] in
theorem measurable_cons {k : ℕ} : Measurable fun p : (I → ℝ) × (Fin k → I → ℝ) =>
    (Fin.cons p.1 p.2 : Fin (k + 1) → I → ℝ) := by
  refine measurable_pi_iff.mpr fun l => ?_
  refine Fin.cases ?_ (fun l => ?_) l
  · simpa using measurable_fst
  · have h : Measurable fun p : (I → ℝ) × (Fin k → I → ℝ) => p.2 l :=
      (measurable_pi_apply l).comp measurable_snd
    simpa using h

/-- The first bridge can be integrated last. -/
theorem lintegral_free {k : ℕ} (f h : Fin (k + 1) → I → ℝ) {A : (Fin (k + 1) → I → ℝ) → ℝ≥0∞}
    (hA : Measurable A) : ∫⁻ T, A T ∂free g f h =
      ∫⁻ t, ∫⁻ T, A (Fin.cons t T) ∂free g (Fin.tail f) (Fin.tail h) ∂raw g (f 0) (h 0) := by
  have hp := measurePreserving_piFinSuccAbove (fun l => raw g (f l) (h l)) 0
  rw [free, ← hp.symm.lintegral_comp hA]
  refine (lintegral_prod _ (hA.comp hp.symm.measurable).aemeasurable).trans ?_
  refine lintegral_congr fun t => lintegral_congr fun T => congrArg A ?_
  exact Fin.insertNth_zero' t T

theorem free_nonneg {k : ℕ} (f h : Fin k → I → ℝ) : ∀ᵐ T ∂free g f h, ∀ l, 0 ≤ T l :=
  ae_all_iff.mpr fun l => (Measure.tendsto_eval_ae_ae (i := l)).eventually (raw_nonneg g (f l) (h l))

/-- The composed operators integrate the squared radii left by all bridges. -/
theorem joint_free {k : ℕ} (f h : Fin k → I → ℝ) (hF : Measurable F) (hq : ∀ x, 0 < q x)
    (hQ : q ≤ 1) : joint g k f h F q =
      ∫⁻ T, (below q).indicator (fun t => F (q - t)) (total T) ∂free g f h := by
  induction k generalizing q with
  | zero =>
    have he (T : Fin 0 → I → ℝ) :
        (below q).indicator (fun t => F (q - t)) (total T) = F q := by
      have ht : total T = 0 := by simp [total]
      rw [ht, indicator_of_mem (show (0 : I → ℝ) ∈ below q from hq), sub_zero]
    simp only [he, lintegral_const]
    rw [free, Measure.pi_of_empty]
    simp [joint]
  | succ k ih =>
    have hm : Measurable fun T : Fin (k + 1) → I → ℝ =>
        (below q).indicator (fun t => F (q - t)) (total T) :=
      (measurable_read hF q).comp (measurable_total (k + 1))
    rw [lintegral_free g f h hm, joint,
      act_raw g _ _ (measurable_joint g k _ _ hF) hq hQ]
    refine lintegral_congr_ae ?_
    filter_upwards [raw_nonneg g (f 0) (h 0)] with t ht
    by_cases hb : t ∈ below q
    · rw [indicator_of_mem hb, ih (q := q - t) _ _ (fun x => sub_pos.mpr (hb x)) ((sub_le_self _ ht).trans hQ)]
      refine lintegral_congr fun T => ?_
      rw [total_cons]
      have hm : total T ∈ below (q - t) ↔ t + total T ∈ below q :=
        forall_congr' fun x => lt_sub_iff_add_lt'
      by_cases hT : total T ∈ below (q - t)
      · rw [indicator_of_mem hT, indicator_of_mem (hm.mp hT), sub_sub]
      · rw [indicator_of_notMem hT, indicator_of_notMem (mt hm.mpr hT)]
    · rw [indicator_of_notMem hb]
      refine Eq.symm ((lintegral_congr_ae ?_).trans lintegral_zero)
      filter_upwards [free_nonneg g (Fin.tail f) (Fin.tail h)] with T hT
      rw [total_cons]
      have h₀ : 0 ≤ total T := Finset.sum_nonneg fun l _ => hT l
      refine indicator_of_notMem (fun hs : ∀ x, (t + total T) x < q x => hb fun x => ?_) _
      exact (le_add_of_nonneg_right (h₀ x)).trans_lt (hs x)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Graph.Bridge
end
