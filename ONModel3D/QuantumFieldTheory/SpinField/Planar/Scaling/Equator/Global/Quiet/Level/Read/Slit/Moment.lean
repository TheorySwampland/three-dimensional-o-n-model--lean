module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Read.Wall.Meter
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Read.Wall.Expense
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Stretched exponential moments for sums of observations. A fixed
number of groups can be combined without an independence assumption.
Within a group the comparison is with the product of the tests. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read.Slit

open Wall Finset MeasureTheory Real
open Prior.Volume (Config integrable)

variable {μ : Measure Config} {f g : Config → ℝ} {A B C D : ℝ}

/-- A bound on the expected stretched exponential with scale A. -/
structure Moment (μ : Measure Config) (f : Config → ℝ) (A B : ℝ) : Prop where
  pos : 0 < A
  continuous : Continuous f
  bound : (∫ x, meter (f x / A) ∂μ) ≤ B

namespace Moment

variable [IsProbabilityMeasure μ]

theorem finite (h : Moment μ f A B) : Integrable (fun x => meter (f x/A)) μ :=
  integrable (meter_continuous.comp (h.continuous.div_const _)) _

theorem zero : Moment μ (fun _ => 0) 1 1 :=
  ⟨one_pos,continuous_const,by norm_num [meter,Real.zero_rpow]⟩

theorem add (h : Moment μ f A B) (k : Moment μ g C D) :
    Moment μ (fun x => f x + g x) (A+C) (B+D) := by
  have hc := h.continuous.add k.continuous
  refine ⟨add_pos h.pos k.pos,hc,?_⟩
  have hi := integrable (meter_continuous.comp (hc.div_const (A+C))) μ
  refine (integral_mono hi (h.finite.add k.finite) (fun _ => meter_average h.pos k.pos)).trans ?_
  simp only [Pi.add_apply,integral_add h.finite k.finite]
  exact add_le_add h.bound k.bound

theorem likelihood (h : Expense μ f A) : Moment μ f A (3+A) := by
  refine ⟨h.pos,h.continuous,?_⟩
  have hi := integrable (meter_continuous.comp (h.continuous.div_const A)) μ
  have hj := integrable h.continuous_exp μ
  refine (integral_mono hi ((integrable_const (exp 1)).add hj) (fun _ => meter_of_exp _)).trans ?_
  simp only [Pi.add_apply,integral_add (integrable_const _) hj,integral_const,probReal_univ,one_smul]
  exact add_le_add exp_one_lt_three.le h.bound

theorem sum {I : Type} {F : I → Config → ℝ} (s : Finset I)
    (h : ∀ i ∈ s, Moment μ (F i) A B) :
    Moment μ (fun x => ∑ i ∈ s, F i x) (1+s.card*A) (1+s.card*B) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (zero (μ := μ))
  | insert i s hi ih =>
    have he := (h i (mem_insert_self ..)).add (ih fun j hj => h j (mem_insert_of_mem hj))
    simp only [sum_insert hi,card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one]
    rw [show 1 + ((s.card:ℝ)+1)*A = A + (1 + s.card*A) by ring,
      show 1 + ((s.card:ℝ)+1)*B = B + (1 + s.card*B) by ring]
    exact he

theorem of_product {I : Type} [Fintype I] {F : I → Config → ℝ} (ha : 0 < A)
    (hc : ∀ i, Continuous (F i)) (h : (∫ x, ∏ i, meter (F i x/A) ∂μ) ≤ B) :
    Moment μ (fun x => ∑ i, F i x) A B := by
  have ht : Continuous (fun x => ∑ i, F i x) := continuous_finsetSum _ fun i _ => hc i
  have hu : Continuous (fun x => ∏ i, meter (F i x/A)) :=
    continuous_finsetProd _ fun i _ => meter_continuous.comp ((hc i).div_const _)
  refine ⟨ha,ht,(integral_mono (integrable (meter_continuous.comp (ht.div_const A)) μ)
    (integrable hu μ) ?_).trans h⟩
  intro x
  change meter ((∑ i, F i x)/A) ≤ _
  rw [Finset.sum_div]
  exact meter_sum ..

omit [IsProbabilityMeasure μ] in
theorem enlarge (h : Moment μ f A B) (he : B ≤ D) : Moment μ f A D :=
  ⟨h.pos,h.continuous,h.bound.trans he⟩

end Moment

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read.Slit
end
