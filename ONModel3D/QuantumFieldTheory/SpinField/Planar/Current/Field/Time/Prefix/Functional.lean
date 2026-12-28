module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-! A countable sum of entrance integrals defines a measure on the
stopped table and the chosen position. Represent the integral before
restricting its support to physical vertices. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Prefix

open Filter MeasureTheory
open scoped ENNReal Classical

variable {Ω : Type} [MeasurableSpace Ω]

structure Functional (Ω : Type) [MeasurableSpace Ω] where
  eval : (Ω → ℝ≥0∞) → ℝ≥0∞
  scale : ∀ (c : ℝ≥0∞) {f : Ω → ℝ≥0∞}, Measurable f →
    eval (fun ω => c * f ω) = c * eval f
  series : ∀ {I : Type} [Countable I] {f : I → Ω → ℝ≥0∞}, (∀ i, Measurable (f i)) →
    eval (fun ω => ∑' i, f i ω) = ∑' i, eval (f i)

namespace Functional

variable (J : Functional Ω)

theorem eval_zero : J.eval (fun _ => 0) = 0 := by
  simpa only [zero_mul] using J.scale 0 (f := fun _ => 0) measurable_const

theorem eval_add {f g : Ω → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) :
    J.eval (fun ω => f ω + g ω) = J.eval f + J.eval g := by
  let F (i : Bool) := if i then f else g
  have hF (i) : Measurable (F i) := by cases i; exact hg; exact hf
  simpa only [tsum_fintype,Fintype.sum_bool,F,ite_true,Bool.false_eq_true,ite_false]
    using J.series hF

def measure : Measure Ω := by
  refine Measure.ofMeasurable (fun s _ => J.eval (s.indicator fun _ => 1)) ?_ ?_
  · simpa only [Set.indicator_empty] using J.eval_zero
  intro F hF hd
  let g (i : ℕ) := (F i).indicator fun _ => (1 : ℝ≥0∞)
  have hg (i) : Measurable (g i) := measurable_const.indicator (hF i)
  refine Eq.trans ?_ (J.series hg)
  refine congrArg J.eval (funext fun ω => ?_)
  by_cases hx : ω ∈ ⋃ i, F i
  · rw [Set.indicator_of_mem hx]
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hx
    rw [tsum_eq_single i]
    · exact (Set.indicator_of_mem hi (fun _ => (1:ℝ≥0∞))).symm
    exact fun j hj => Set.indicator_of_notMem
      (fun h => Set.disjoint_left.mp (hd hj) h hi) _
  rw [Set.indicator_of_notMem hx]
  exact (tsum_eq_zero_iff.mpr fun i => Set.indicator_of_notMem
    (fun hi => hx (Set.mem_iUnion.mpr ⟨i,hi⟩)) _).symm

theorem measure_apply (s : Set Ω) (hs : MeasurableSet s) :
    J.measure s = J.eval (s.indicator fun _ => 1) := Measure.ofMeasurable_apply s hs

private theorem series_eq (a b : ℕ → ℝ≥0∞) (h₀ : b 0 = a 0)
    (h : ∀ n, b n + a (n+1) = b (n+1)) : ∑' n, a n = ⨆ n, b n := by
  have he (n : ℕ) : ∑ i ∈ Finset.range (n+1), a i = b n := by
    induction n with
    | zero => simpa only [Nat.zero_add,Finset.range_one,Finset.sum_singleton] using h₀.symm
    | succ n ih => rw [Finset.sum_range_succ,ih,h]
  rw [ENNReal.tsum_eq_iSup_nat' (N := fun n => n+1) (tendsto_add_atTop_nat 1)]
  exact iSup_congr he

theorem increasing {f : ℕ → Ω → ℝ≥0∞} (hf : ∀ n, Measurable (f n)) (h : Monotone f) :
    J.eval (fun ω => ⨆ n, f n ω) = ⨆ n, J.eval (f n) := by
  let g : ℕ → Ω → ℝ≥0∞
    | 0 => f 0
    | n+1 => fun ω => f (n+1) ω - f n ω
  have hg (i) : Measurable (g i) := by
    cases i with
    | zero => exact hf _
    | succ i => exact (hf _).sub (hf _)
  have he (n : ℕ) (ω : Ω) : f n ω + g (n+1) ω = f (n+1) ω :=
    add_tsub_cancel_of_le (h (Nat.le_succ n) ω)
  have hs (ω : Ω) : (∑' i, g i ω) = ⨆ n, f n ω :=
    series_eq _ _ rfl fun n => he n ω
  simp_rw [← hs]
  rw [J.series hg]
  refine series_eq _ _ rfl (fun n => ?_)
  rw [← J.eval_add (hf n) (hg (n+1))]
  exact congrArg J.eval (funext (he n))

theorem integral {f : Ω → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ ω, f ω ∂J.measure) = J.eval f := by
  refine @Measurable.ennreal_induction Ω _ (fun f => (∫⁻ ω, f ω ∂J.measure) = J.eval f)
    ?_ ?_ ?_ f hf
  · intro c s hs
    rw [lintegral_indicator hs,setLIntegral_const,J.measure_apply _ hs]
    rw [← J.scale _ (measurable_const.indicator hs)]
    refine congrArg J.eval (funext fun ω => ?_)
    by_cases h : ω ∈ s <;> simp [h]
  · intro f g _ hf hg ih ik
    change (∫⁻ ω, f ω + g ω ∂J.measure) = J.eval (fun ω => f ω + g ω)
    rw [lintegral_add_left hf,ih,ik,J.eval_add hf hg]
  intro f hf h ih
  rw [lintegral_iSup hf h,J.increasing hf h]
  exact iSup_congr ih

end Functional
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Prefix
end
