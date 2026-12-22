module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Swap

/-! Response comparisons at a fixed terminal window. The bridge integrals below are unnormalized and include the mass of the external endpoint. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain

open MeasureTheory
open scoped ENNReal
open Sector
variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
    (g : Graph I E) {q r : I → ℝ} {a b x : I} {p n : I → ℕ} {S : Finset I}

variable {F H : (I → ℝ) → ℝ}

def see (q : I → ℝ) (a b : I) (F : (I → ℝ) → ℝ) :=
  ∫ t, F (t 0) ∂Marked.law g q a b

def outer (q : I → ℝ) (a : I) (D : Finset I) (F : (I → ℝ) → ℝ) :=
  ∑ b ∈ D, see g q a b F

def innerSum (q : I → ℝ) (D : Finset I) (F : (I → ℝ) → ℝ) :=
  ∑ a ∈ D, outer g q a D F

def row (q : I → ℝ) (a : I) (D : Finset I) :=
  ∑ b ∈ D, response g q a b

def mag (q : I → ℝ) (D : Finset I) := ∑ a ∈ D, row g q a D

def probe (q : I → ℝ) (D Y : Finset I) :=
  ∑ a ∈ D, Trial.markMass g q a D Y

theorem see_const (hq : 0 ≤ q) (a b : I) (c : ℝ) :
    see g q a b (fun _ => c) = response g q a b * c := by
  rw [see,integral_const,Marked.law_real _ _ _ hq,smul_eq_mul]

theorem see_mul (a b : I) (q : I → ℝ) (c : ℝ) (F : (I → ℝ) → ℝ) :
    see g q a b (fun r => c * F r) = c * see g q a b F := integral_const_mul ..

theorem see_sub (hq : 0 ≤ q) (a b : I) (hF : Continuous F) (hH : Continuous H) :
    see g q a b (fun r => F r - H r) = see g q a b F - see g q a b H :=
  integral_sub (integrable_end g hq _ _ hF) (integrable_end g hq _ _ hH)

theorem see_sum {α : Type} (hq : 0 ≤ q) (a b : I)
    (D : Finset α) {f : α → (I → ℝ) → ℝ} (hc : ∀ i, Continuous (f i)) :
    see g q a b (fun r => ∑ i ∈ D, f i r) = ∑ i ∈ D, see g q a b (f i) :=
  integral_finsetSum _ fun i _ => integrable_end g hq _ _ (hc i)

theorem see_mono (hq : 0 ≤ q) (a b : I) (hF : Continuous F) (hH : Continuous H)
    (hm : ∀ r : I → ℝ, 0 ≤ r → r ≤ q → F r ≤ H r) : see g q a b F ≤ see g q a b H :=
  integral_mono_ae (integrable_end g hq a b hF) (integrable_end g hq a b hH)
    ((Marked.law_bound g a b hq).mono fun _ ht => hm _ ht.1 ht.2)

theorem switch (hq : 0 ≤ q) (hQ : q ≤ 1) (a b i j : I) :
    see g q a b (fun r => response g r i j) =
      see g q i j (fun r => response g r a b) := by
  have ht := congrFun (act_comm (bare g a b) (bare g i j) (measurable_Z g)) q
  rw [read_end g a b hq hQ (continuous_response g i j)
      (fun _ _ _ => response_nonneg ..) (fun _ h _ => read_simple g i j h),
    read_end g i j hq hQ (continuous_response g a b)
      (fun _ _ _ => response_nonneg ..) (fun _ h _ => read_simple g a b h)] at ht
  have he := congrArg ENNReal.toReal
    ((ENNReal.mul_right_inj (Z_pos g q).ne' (Z_top g q)).mp ht)
  rwa [ENNReal.toReal_ofReal (integral_nonneg fun _ => response_nonneg ..),
    ENNReal.toReal_ofReal (integral_nonneg fun _ => response_nonneg ..)] at he

omit [DecidableEq I] in
theorem continuous_row (a : I) (D : Finset I) : Continuous fun r => row g r a D :=
  continuous_finsetSum _ fun _ _ => continuous_response ..

omit [DecidableEq I] in
theorem continuous_mag (D : Finset I) : Continuous fun r => mag g r D :=
  continuous_finsetSum _ fun _ _ => continuous_row ..

omit [DecidableEq I] in
theorem continuous_probe (D Y : Finset I) : Continuous fun r => probe g r D Y :=
  continuous_finsetSum _ fun _ _ => continuous_finsetSum _ fun _ _ =>
    continuous_finsetSum _ fun _ _ => (continuous_pairResponse ..).div_const _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain
end
