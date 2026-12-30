module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Amplitude.Volume.Blend
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A common exponential bound for a fixed number of likelihood
corrections. Neither independence nor a bound on the volume enters
when the corrections are added. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read.Wall

open Real MeasureTheory Finset
open Prior.Volume (Config integrable)

variable {μ : Measure Config} {f g : Config → ℝ} {A B : ℝ}

structure Expense (μ : Measure Config) (f : Config → ℝ) (A : ℝ) : Prop where
  one : 1 ≤ A
  continuous : Continuous f
  bound : (∫ x, exp (f x / A) ∂μ) ≤ A

namespace Expense

theorem pos (h : Expense μ f A) : 0 < A := zero_lt_one.trans_le h.one

theorem continuous_exp (h : Expense μ f A) : Continuous fun x => exp (f x / A) :=
  Real.continuous_exp.comp (h.continuous.div_const _)

theorem of_exp (hf : Continuous f) (hb : (∫ x, exp (f x) ∂μ) ≤ 1) : Expense μ f 1 :=
  ⟨le_rfl,hf,by simpa only [div_one] using hb⟩

variable [IsProbabilityMeasure μ]

theorem zero : Expense μ (fun _ => 0) 1 :=
  of_exp continuous_const (by simp)

theorem mono (h : Expense μ g A) (hf : Continuous f) (hle : ∀ x, f x ≤ g x) :
    Expense μ f A := by
  refine ⟨h.one,hf,(integral_mono
    (integrable (Real.continuous_exp.comp (hf.div_const _)) μ)
    (integrable h.continuous_exp μ) ?_).trans h.bound⟩
  exact fun x => exp_le_exp.mpr (div_le_div_of_nonneg_right (hle x) h.pos.le)

theorem add (h : Expense μ f A) (k : Expense μ g B) :
    Expense μ (fun x => f x + g x) (A+B) := by
  refine ⟨h.one.trans (le_add_of_nonneg_right k.pos.le),h.continuous.add k.continuous,?_⟩
  have hf := integrable h.continuous_exp μ
  have hg := integrable k.continuous_exp μ
  have hi := integrable (Real.continuous_exp.comp
    ((h.continuous.add k.continuous).div_const (A+B))) μ
  refine (integral_mono hi (hf.add hg) ?_).trans ?_
  · intro x
    let r := max (f x/A) (g x/B)
    have h₁ : f x ≤ r*A := (div_le_iff₀ h.pos).mp (le_max_left ..)
    have h₂ : g x ≤ r*B := (div_le_iff₀ k.pos).mp (le_max_right ..)
    have h₃ : (f x + g x)/(A+B) ≤ r := (div_le_iff₀ (add_pos h.pos k.pos)).mpr
      (by rw [mul_add]; exact add_le_add h₁ h₂)
    refine (exp_le_exp.mpr h₃).trans ?_
    change exp (max _ _) ≤ exp (f x/A) + exp (g x/B)
    rw [Real.exp_monotone.map_max]
    exact max_le (le_add_of_nonneg_right (exp_pos _).le) (le_add_of_nonneg_left (exp_pos _).le)
  · simp only [Pi.add_apply,integral_add hf hg]
    exact add_le_add h.bound k.bound

theorem raise (h : Expense μ f A) (hle : A+1 ≤ B) : Expense μ f B := by
  have hab := (le_add_of_nonneg_right zero_le_one).trans hle
  refine ⟨h.one.trans hab,h.continuous,?_⟩
  have hi := integrable (Real.continuous_exp.comp (h.continuous.div_const B)) μ
  have hj := integrable h.continuous_exp μ
  refine (integral_mono hi (hj.add (integrable_const 1)) ?_).trans ?_
  · intro x
    rcases le_total 0 (f x) with hx|hx
    · exact le_add_of_le_of_nonneg (exp_le_exp.mpr (div_le_div_of_nonneg_left hx h.pos hab))
        zero_le_one
    exact le_add_of_nonneg_of_le (exp_pos _).le
      (exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg hx (h.pos.le.trans hab)))
  · simp only [Pi.add_apply,integral_add hj (integrable_const _),integral_const,probReal_univ,one_smul]
    exact (add_le_add h.bound le_rfl).trans hle

theorem sum {ι : Type*} (s : Finset ι) {X : ι → Config → ℝ}
    (h : ∀ i ∈ s, Expense μ (X i) A) :
    Expense μ (fun x => ∑ i ∈ s, X i x) (s.card * A + 1) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (zero (μ := μ))
  | insert i s hi ih =>
    have he := (h i (mem_insert_self i s)).add (ih fun j hj => h j (mem_insert_of_mem hj))
    simp only [sum_insert hi,card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    rw [add_comm _ A,add_assoc]
    exact he

end Expense

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read.Wall
end
