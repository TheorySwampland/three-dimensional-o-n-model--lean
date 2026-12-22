module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Continuity
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! Absolute time in the ordinary XY bridge, as in `os/vector/suffix.md`
(3). A record stores the current table of remaining squared radii and
its predecessors, most recent first. The spatial word is kept separately.
At an arrival there is no entry yet for the pending holding time. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge

open MeasureTheory
open scoped ENNReal

/-- A history with `h 0` the present table. Before time zero the table
is extended constantly, so looking back never requires a default value. -/
abbrev History (I : Type) := ℕ → I → ℝ

variable {I : Type}

/-- Start with the given absolute time at each vertex. -/
def initial (q : I → ℝ) : History I := fun _ => q

def earlier (n : ℕ) (h : History I) : History I := fun k => h (k+n)

@[simp] theorem earlier_zero (h : History I) : earlier 0 h = h := rfl

theorem earlier_add (m n : ℕ) (h : History I) :
    earlier (m+n) h = earlier m (earlier n h) := by
  funext k
  simp only [earlier,Nat.add_assoc]

theorem measurable_earlier (n : ℕ) : Measurable (earlier n (I := I)) :=
  Measurable.of_eval fun k => measurable_pi_apply (k+n)

variable [DecidableEq I]

/-- Pay the time `h 0 a - t` at `a`, leaving `t` for future visits. -/
def record (a : I) (h : History I) (t : ℝ) : History I
  | 0 => Function.update (h 0) a t
  | n+1 => h n

@[simp] theorem record_zero (a : I) (h : History I) (t : ℝ) :
    record a h t 0 = Function.update (h 0) a t := rfl

@[simp] theorem record_succ (a : I) (h : History I) (t : ℝ) (n : ℕ) :
    record a h t (n+1) = h n := rfl

@[simp] theorem earlier_succ_record (a : I) (h : History I) (t : ℝ) (n : ℕ) :
    earlier (n+1) (record a h t) = earlier n h := rfl

theorem record_nonneg {a : I} {h : History I} {t : ℝ}
    (hh : 0 ≤ h 0) (ht : 0 ≤ t) : 0 ≤ record a h t 0 := by
  intro i
  by_cases hi : i = a
  · subst i
    simpa only [Pi.zero_apply,record_zero,Function.update_self] using ht
  · rw [record_zero,Function.update_of_ne hi]
    exact hh i

theorem record_le {a : I} {h : History I} {t : ℝ} (ht : t ≤ h 0 a) :
    record a h t 0 ≤ h 0 := by
  intro i
  by_cases hi : i = a
  · subst i
    simpa only [record_zero,Function.update_self] using ht
  · rw [record_zero,Function.update_of_ne hi]

theorem measurable_record (a : I) :
    Measurable (fun p : History I × ℝ => record a p.1 p.2) := by
  apply Measurable.of_eval
  intro n
  cases n with
  | zero =>
    apply Measurable.of_eval
    intro i
    by_cases hi : i = a
    · subst i
      simpa only [record_zero,Function.update_self] using
        (measurable_snd : Measurable (fun p : History I × ℝ => p.2))
    · simp only [record_zero,Function.update_of_ne hi]
      exact (measurable_pi_apply i).comp ((measurable_pi_apply 0).comp measurable_fst)
  | succ n => exact (measurable_pi_apply n).comp measurable_fst

theorem measurable_record_at (a : I) (h : History I) : Measurable (record a h) :=
  (measurable_record a).comp (measurable_const.prodMk measurable_id)

/-- Integration over one actual stay. The new value of the squared
radius is the integration variable. Both the stay and the residue are positive. -/
def hold (a : I) (f : History I → ℝ≥0∞) (h : History I) : ℝ≥0∞ :=
  ∫⁻ t in Set.Ioo 0 (h 0 a), f (record a h t)

theorem measurable_hold (a : I) {f : History I → ℝ≥0∞} (hf : Measurable f) :
    Measurable (hold a f) := by
  let S : Set (History I × ℝ) := {p | 0 < p.2 ∧ p.2 < p.1 0 a}
  have hq : Measurable fun p : History I × ℝ => p.1 0 a :=
    (measurable_pi_apply a).comp ((measurable_pi_apply 0).comp measurable_fst)
  have hs : MeasurableSet S := by
    change MeasurableSet ({p : History I × ℝ | 0 < p.2} ∩ {p | p.2 < p.1 0 a})
    exact (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_lt measurable_snd hq)
  have hm := ((hf.comp (measurable_record a)).indicator hs).lintegral_prod_right'
    (ν := (volume : Measure ℝ))
  convert hm using 1
  funext h
  rw [hold,← lintegral_indicator measurableSet_Ioo]
  rfl

theorem hold_congr (a : I) (h : History I) {f k : History I → ℝ≥0∞}
    (he : ∀ t ∈ Set.Ioo 0 (h 0 a), f (record a h t) = k (record a h t)) :
    hold a f h = hold a k h :=
  setLIntegral_congr_fun measurableSet_Ioo fun t ht => he t ht

theorem hold_mono (a : I) (h : History I) {f k : History I → ℝ≥0∞}
    (he : ∀ t ∈ Set.Ioo 0 (h 0 a), f (record a h t) ≤ k (record a h t)) :
    hold a f h ≤ hold a k h :=
  setLIntegral_mono' measurableSet_Ioo he

theorem hold_add (a : I) {f : History I → ℝ≥0∞} (hf : Measurable f)
    (k : History I → ℝ≥0∞) (h : History I) :
    hold a (fun u => f u + k u) h = hold a f h + hold a k h :=
  lintegral_add_left (hf.comp (measurable_record_at a h)) _

theorem hold_const_mul (a : I) (c : ℝ≥0∞) {f : History I → ℝ≥0∞} (hf : Measurable f)
    (h : History I) : hold a (fun u => c * f u) h = c * hold a f h :=
  lintegral_const_mul _ (hf.comp (measurable_record_at a h))

theorem hold_tsum {α : Type*} [Countable α] (a : I) {f : α → History I → ℝ≥0∞}
    (hf : ∀ i, Measurable (f i)) (h : History I) :
    hold a (fun u => ∑' i, f i u) h = ∑' i, hold a (f i) h :=
  lintegral_tsum fun i => ((hf i).comp (measurable_record_at a h)).aemeasurable

@[simp] theorem hold_zero (a : I) (h : History I) : hold a (fun _ => 0) h = 0 := by
  simp [hold]

/-- Read a continuous nonnegative terminal function in ordinary real
coordinates. Replacing the open interval by a half-open one costs no mass. -/
theorem hold_real (a : I) {F : (I → ℝ) → ℝ} (hc : Continuous F)
    (h : History I) (hh : 0 ≤ h 0) (hn : ∀ q, 0 ≤ q → q ≤ h 0 → 0 ≤ F q) :
    hold a (fun u => ENNReal.ofReal (F (u 0))) h =
      ENNReal.ofReal (∫ t in (0 : ℝ)..h 0 a, F (Function.update (h 0) a t)) := by
  have ha : 0 ≤ h 0 a := hh a
  have ht : Continuous fun t => F (Function.update (h 0) a t) :=
    hc.comp ((continuous_update (A := fun _ : I => ℝ) a).comp
      (continuous_const.prodMk continuous_id))
  rw [hold,Measure.restrict_congr_set Ioo_ae_eq_Ioc,intervalIntegral.integral_of_le ha,
    ofReal_integral_eq_lintegral_ofReal (ht.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)]
  · rfl
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t hmem
    exact hn _ (record_nonneg (a := a) hh hmem.1.le) (record_le hmem.2)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge
end
