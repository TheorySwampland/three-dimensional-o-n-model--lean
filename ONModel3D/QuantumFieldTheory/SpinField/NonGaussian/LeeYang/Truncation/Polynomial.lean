module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Truncation.Window
public import Mathlib.RingTheory.Polynomial.Pochhammer

/-! With unit limiting chain masses, each mixed limit is a polynomial in the number of labelled chains. A bounded polynomial recovers its vacuum value. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Truncation

open Polynomial Filter Set
open scoped Topology
open Complex (I)
open StatisticalMechanics.LeeYang
open Pole (Resolves blade)
variable {p q u : ℝ[X]} {d n k : ℕ} {s t r R A B : ℝ} {z : ℂ}

def InCount (b : ℕ → ℝ) : Prop := ∃ p : ℝ[X], ∀ n : ℕ, b n = p.eval (n:ℝ)

variable {a b : ℕ → ℝ}

theorem InCount.add (ha : InCount a) (hb : InCount b) :
    InCount (fun j => a j + b j) := by
  obtain ⟨p,hp⟩ := ha
  obtain ⟨q,hq⟩ := hb
  exact ⟨p+q,fun j => by simp only [eval_add,hp,hq]⟩

theorem InCount.sub (ha : InCount a) (hb : InCount b) :
    InCount (fun j => a j - b j) := by
  obtain ⟨p,hp⟩ := ha
  obtain ⟨q,hq⟩ := hb
  exact ⟨p-q,fun j => by simp only [eval_sub,hp,hq]⟩

theorem InCount.weight (i : ℕ) (s : ℝ) : InCount (fun j => (j.choose i : ℝ)*s) := by
  refine ⟨descPochhammer ℝ i * C (s/i.factorial),fun j => ?_⟩
  rw [eval_mul,eval_C,descPochhammer_eval_eq_descFactorial,Nat.descFactorial_eq_factorial_mul_choose,
    Nat.cast_mul]
  field_simp

theorem InCount.sum {ι : Type*} {u : ι → ℕ → ℝ} (S : Finset ι)
    (h : ∀ i ∈ S, InCount (u i)) : InCount (fun n => ∑ i ∈ S, u i n) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert j S hj ih =>
    simp only [Finset.sum_insert hj]
    exact (h _ (Finset.mem_insert_self ..)).add
      (ih (fun i hi => h _ (Finset.mem_insert_of_mem hi)))

theorem InCount.constant (h : InCount b) (hb : ∀ n, 0 ≤ b n ∧ b n ≤ B) (n : ℕ) :
    b n = b 0 := by
  obtain ⟨p,hp⟩ := h
  by_cases hh : 0 < p.degree
  · have ht := p.tendsto_norm_atTop hh (z := fun n : ℕ => (n:ℝ))
      (by simpa using (tendsto_natCast_atTop_atTop (R := ℝ)))
    obtain ⟨j,hj⟩ := (ht.eventually (eventually_gt_atTop B)).exists
    rw [← hp j,Real.norm_eq_abs,abs_of_nonneg (hb j).1] at hj
    exact False.elim (hj.not_ge (hb j).2)
  rw [hp,hp,eq_C_of_degree_le_zero (le_of_not_gt hh),eval_C,eval_C]

theorem polynomial_of_finite (h : ∀ j, k < j → quotientTerm 1 b j = 0) : InCount b := by
  have he (n : ℕ) : b n = ∑ j ∈ Finset.range (n+1), (n.choose j:ℝ)*quotientTerm 1 b j := by
    rw [Finset.sum_range_succ,Nat.choose_self,Nat.cast_one,one_mul,quotientTerm_eq 1 b n]
    simp only [Pi.one_apply,mul_one,add_sub_cancel]
  have hf (n : ℕ) : b n = ∑ j ∈ Finset.range (k+1), (n.choose j:ℝ)*quotientTerm 1 b j := by
    rw [he]
    rcases le_total k n with hl|hl
    · symm
      exact Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hl)) fun j _ hj => by
        rw [h j (by simp at hj;omega),mul_zero]
    exact Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hl)) fun j _ hj => by
      rw [Nat.choose_eq_zero_of_lt (by simp at hj;omega),Nat.cast_zero,zero_mul]
  rw [funext hf]
  exact InCount.sum (u := fun j n => (n.choose j:ℝ)*quotientTerm 1 b j) _
    fun j _ => InCount.weight j _

theorem polynomial_limit {ι : Type*} {f : Filter ι} [f.NeBot] {x y : ι → ℕ → ℝ}
    (ha : Tendsto x f (𝓝 1)) (hb : Tendsto y f (𝓝 b))
    (he : ∀ᶠ j in f, WindowBound k (x j) (y j)) : InCount b :=
  polynomial_of_finite fun _ hn => window_limit ha hb he (by simp) hn

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Truncation
end
