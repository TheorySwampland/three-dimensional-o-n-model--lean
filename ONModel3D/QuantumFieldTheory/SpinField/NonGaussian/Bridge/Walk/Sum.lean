module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Path
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Sector.Comparison

/-! Sum chronological continuations with any measurable terminal
reading. The first jump consumes the holding time at its tail only. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Walk

open MeasureTheory
open scoped ENNReal

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] (g : Graph I E)

abbrev Reading (I : Type) := I → History I → ℝ≥0∞

def step (F : Reading I) (a : I) (h : History I) : ℝ≥0∞ :=
  ∑ j, ENNReal.ofReal (g.jump a j) * hold a (F j) h

def series (T : Reading I) (a : I) (h : History I) : ℝ≥0∞ :=
  ∑' w : List I, run g a w (T (finish a w)) h

theorem measurable_series {T : Reading I} (ht : ∀ a, Measurable (T a)) (a : I) :
    Measurable (series g T a) :=
  Measurable.tsum fun w => measurable_run g a w (ht _)

theorem unfold_series {T : Reading I} (ht : ∀ a, Measurable (T a)) (a : I) (h : History I) :
    series g T a h = T a h + step g (series g T) a h := by
  rw [series,tsum_list]
  simp only [finish_nil,run_nil,finish_cons,run_cons,ENNReal.tsum_mul_left,step]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun j _ => ?_)
  rw [← hold_tsum a (f := fun w => run g j w (T (finish j w))) (fun w =>
    measurable_run g j w (ht _))]
  rfl

private def short (T : Reading I) (n : ℕ) (a : I) (h : History I) : ℝ≥0∞ :=
  ∑' w : List I, if w.length < n then run g a w (T (finish a w)) h else 0

private theorem short_succ {T : Reading I} (ht : ∀ a, Measurable (T a)) (n : ℕ)
    (a : I) (h : History I) :
    short g T (n+1) a h = T a h + step g (short g T n) a h := by
  rw [short,tsum_list]
  simp only [List.length_nil,Nat.succ_pos,ite_true,run_nil,finish_nil,List.length_cons,
    Nat.succ_lt_succ_iff,run_cons,finish_cons,step]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun j _ => ?_)
  let f (w : List I) := if w.length < n then run g j w (T (finish j w)) else 0
  have hm (w : List I) : Measurable (f w) := by
    unfold f
    split
    · exact measurable_run _ _ _ (ht _)
    · exact measurable_const
  have he : short g T n j = fun u => ∑' w, f w u := by
    funext u
    simp only [short,f,ite_apply,Pi.zero_apply]
  rw [he,hold_tsum _ hm,← ENNReal.tsum_mul_left]
  exact tsum_congr fun w => by
    unfold f
    split
    · rfl
    · simp [hold]

theorem step_mono {F K : Reading I} (a : I) (h : History I) (hh : 0 ≤ h 0)
    (he : ∀ j u, 0 ≤ u 0 → u 0 ≤ h 0 → F j u ≤ K j u) : step g F a h ≤ step g K a h :=
  Finset.sum_le_sum fun j _ => mul_le_mul_right
    (hold_mono _ _ fun _ ht => he j _ (record_nonneg hh ht.1.le) (record_le ht.2.le)) _

theorem step_add {F K : Reading I} (hf : ∀ j, Measurable (F j)) (a : I) (h : History I) :
    step g (F+K) a h = step g F a h + step g K a h := by
  unfold step
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← mul_add,← hold_add _ (hf j)]
  rfl

theorem series_le {T F : Reading I} (ht : ∀ a, Measurable (T a)) {Q : I → ℝ}
    (hs : ∀ a h, 0 ≤ h 0 → h 0 ≤ Q → T a h + step g F a h ≤ F a h)
    (a : I) (h : History I) (hh : 0 ≤ h 0) (hQ : h 0 ≤ Q) :
    series g T a h ≤ F a h := by
  have hu (n : ℕ) (i : I) (u : History I) (h₀ : 0 ≤ u 0) (hq : u 0 ≤ Q) :
      short g T n i u ≤ F i u := by
    induction n generalizing i u with
    | zero => simp [short]
    | succ n ih =>
      rw [short_succ g ht]
      exact (add_le_add le_rfl (step_mono g i u h₀ fun j v hv hv' =>
        ih j v hv (hv'.trans hq))).trans (hs i u h₀ hq)
  rw [series,tsum_eq_iSup_sum]
  refine iSup_le fun s => ?_
  let n := s.sup List.length + 1
  refine le_trans ?_ (hu n a h hh hQ)
  refine le_trans ?_ (sum_le_tsum (f := fun w : List I =>
    if w.length < n then run g a w (T (finish a w)) h else 0) s)
  exact Finset.sum_le_sum fun w hw =>
    le_of_eq (ite_eq_left (show w.length < n from Nat.lt_succ_of_le (Finset.le_sup hw))).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Walk
end
