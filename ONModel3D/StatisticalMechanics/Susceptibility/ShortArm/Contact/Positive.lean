module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Sign.Flip
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.SpecialFunctions.Exponential

/-! Nonnegative Fourier coefficients on the finite sign group. Testing
against every weight with nonnegative coefficients gives a convenient
multiplication rule without choosing an enumeration of the characters. -/

@[expose] public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Contact

open FixedCenter.Large.Sign (unit)
open Filter
open scoped Topology

variable {I : Type} [Fintype I] [DecidableEq I] {F G : (I → ℤˣ) → ℝ}

def Spectrum (G : (I → ℤˣ) → ℝ) : Prop :=
  ∀ χ : (I → ℤˣ) →* ℝ, 0 ≤ ∑ s, χ s * G s

def Positive (F : (I → ℤˣ) → ℝ) : Prop :=
  ∀ G, Spectrum G → Spectrum (fun s => F s * G s)

private theorem spectrum_one : Spectrum (fun _ : I → ℤˣ => (1:ℝ)) := by
  intro χ
  simp only [mul_one]
  by_cases h : ∀ s, χ s = 1
  · exact Finset.sum_nonneg fun i _ => (h i).symm ▸ zero_le_one
  push Not at h
  obtain ⟨t,ht⟩ := h
  have he : (χ t - 1) * ∑ s, χ s = 0 := by
    rw [sub_mul, one_mul, sub_eq_zero, Finset.mul_sum]
    exact Fintype.sum_equiv (Equiv.mulLeft t) _ _ fun s => (map_mul χ t s).symm
  exact ((mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr ht)).ge

namespace Positive

theorem sum_nonneg (hF : Positive F) : 0 ≤ ∑ s, F s := by
  simpa using hF _ spectrum_one 1

theorem const {c : ℝ} (hc : 0 ≤ c) : Positive (fun _ : I → ℤˣ => c) := by
  intro g hg χ
  simp only [mul_left_comm _ c, ← Finset.mul_sum]
  exact mul_nonneg hc (hg χ)

theorem single (i : I) : Positive (fun s => unit (s i)) := by
  let e : (I → ℤˣ) →* ℝ := ⟨⟨fun s => unit (s i), by simp⟩,fun s t => by simp⟩
  intro g hg χ
  simpa only [MonoidHom.mul_apply,mul_assoc] using! hg (χ * e)

theorem add (hF : Positive F) (hG : Positive G) : Positive (fun s => F s + G s) := by
  intro g hg χ
  simp only [add_mul,mul_add,Finset.sum_add_distrib]
  exact add_nonneg (hF g hg χ) (hG g hg χ)

theorem mul (hF : Positive F) (hG : Positive G) : Positive (fun s => F s * G s) := by
  intro g hg
  simpa only [mul_assoc] using hF _ (hG g hg)

theorem pow (hF : Positive F) (n : ℕ) : Positive (fun s => F s ^ n) := by
  induction n with
  | zero => simpa only [pow_zero] using const (I := I) zero_le_one
  | succ n ih => simpa only [pow_succ] using ih.mul hF

theorem sum {K : Type*} (S : Finset K) {f : K → (I → ℤˣ) → ℝ}
    (hf : ∀ i ∈ S, Positive (f i)) : Positive (fun s => ∑ i ∈ S, f i s) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using const (I := I) (le_refl (0:ℝ))
  | insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self ..)).add (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

theorem prod {K : Type*} (S : Finset K) {f : K → (I → ℤˣ) → ℝ}
    (hf : ∀ i ∈ S, Positive (f i)) : Positive (fun s => ∏ i ∈ S, f i s) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty] using const (I := I) zero_le_one
  | insert i S hi ih =>
    simp only [Finset.prod_insert hi]
    exact (hf i (Finset.mem_insert_self ..)).mul (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

private theorem series (hF : Positive F) (k : ℕ → ℕ)
    (h : ∀ s, HasSum (fun n => F s ^ k n / ((k n).factorial:ℝ)) (G s)) : Positive G := by
  intro g hg χ
  have ht := tendsto_finsetSum Finset.univ (fun s _ =>
    ((((h s).tendsto_sum_nat).mul_const (g s)).const_mul (χ s)))
  refine ge_of_tendsto ht (.of_forall fun n => ?_)
  have hp : Positive (fun s => ∑ i ∈ Finset.range n, F s ^ k i / ((k i).factorial:ℝ)) := by
    refine sum _ fun i _ => ?_
    simp only [div_eq_mul_inv]
    exact (hF.pow _).mul (const (by positivity))
  exact hp g hg χ

theorem exp (hF : Positive F) : Positive (fun s => Real.exp (F s)) := by
  refine hF.series id fun s => ?_
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp (F s)

theorem cosh (hF : Positive F) : Positive (fun s => Real.cosh (F s)) :=
  hF.series (2 * ·) fun s => Real.hasSum_cosh (F s)

end Positive

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Contact
