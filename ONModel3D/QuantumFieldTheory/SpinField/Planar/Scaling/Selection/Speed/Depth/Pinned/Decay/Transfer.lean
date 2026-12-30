module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Reverse
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Moments of an inner reading in the free cube. If the k-th moments in the
full state grow at most like a fixed power of k to the k, the tail in the
free cube is a stretched exponential, so all moments there are bounded. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Pinned

open MeasureTheory Filter StatisticalMechanics NonGaussian
open Stress.Fixed (IsBoundedObservable)
open Stress.Fixed.Construction (freeCube ReverseAt reverseMoment_of_twist)
open scoped Topology
local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω}

/-- Growth of the moments. -/
@[expose] def Grows (ν : ProbabilityMeasure Ω) (B : ℕ) (X : Ω → ℝ) : Prop :=
  ∀ m : ℕ, 1 ≤ m → (∫ σ, |X σ|^m ∂ν.toMeasure) ≤ ((B*m : ℕ):ℝ)^(B*m)

private noncomputable def order (B n : ℕ) : ℕ := ⌊(n:ℝ)^((1:ℝ)/(2*B)) / B⌋₊

private noncomputable def tail (B : ℕ) (γ c C : ℝ) (n : ℕ) : ℝ :=
  if order B n = 0 then 1 else C * Real.exp (-(c * (order B n * (Real.log n / 2))^γ))

/-- Markov at the best order. -/
private theorem rare {B n : ℕ} (hB : 1 ≤ B) (hn : 1 ≤ n) {X : Ω → ℝ} (hX : IsBoundedObservable X)
    (hg : Grows ν B X) (hm : order B n ≠ 0) :
    ν.toMeasure.real {σ | (n:ℝ) ≤ |X σ|} ≤ Real.exp (-(order B n * (Real.log n / 2))) := by
  let m := order B n
  have hn₀ : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have hB₀ : (0:ℝ) < B := Nat.cast_pos.mpr hB
  have hm₁ : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm
  have h₁ : ((B*m : ℕ):ℝ) ≤ (n:ℝ)^((1:ℝ)/(2*B)) := by
    have := Nat.floor_le (show 0 ≤ (n:ℝ)^((1:ℝ)/(2*B)) / B by positivity)
    rw [le_div_iff₀ hB₀] at this
    push_cast
    rw [mul_comm]
    exact this
  have h₂ : ((B*m : ℕ):ℝ)^(B*m) ≤ (n:ℝ)^((m:ℝ)/2) := by
    refine (pow_le_pow_left₀ (Nat.cast_nonneg _) h₁ _).trans_eq ?_
    rw [← Real.rpow_mul_natCast hn₀.le]
    congr 1
    push_cast
    field_simp
  have hi : Integrable (fun σ => |X σ|^m) ν.toMeasure := by
    obtain ⟨hx,K,hK⟩ := hX
    exact Integrable.of_bound (hx.abs.pow_const m).aestronglyMeasurable (K^m) (.of_forall fun σ => by
      rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hK σ) m)
  have h₃ := mul_meas_ge_le_integral_of_nonneg (μ := ν.toMeasure) (.of_forall fun σ => pow_nonneg (abs_nonneg (X σ)) m) hi
    ((n:ℝ)^m)
  have hs : {σ | (n:ℝ)^m ≤ |X σ|^m} = {σ | (n:ℝ) ≤ |X σ|} := by
    ext σ
    exact pow_le_pow_iff_left₀ hn₀.le (abs_nonneg _) (by omega)
  rw [hs] at h₃
  have h₄ := h₃.trans ((hg m hm₁).trans h₂)
  have h₅ : (0:ℝ) < (n:ℝ)^m := by positivity
  rw [mul_comm,← le_div_iff₀ h₅] at h₄
  refine h₄.trans_eq ?_
  rw [← Real.rpow_natCast (n:ℝ) m,← Real.rpow_sub hn₀,Real.rpow_def_of_pos hn₀]
  congr 1
  change _ = -((m:ℝ) * _)
  ring

private theorem summable_tail {B : ℕ} (hB : 1 ≤ B) {γ c C : ℝ} (hγ : 0 < γ) (hc : 0 < c) (hC : 0 < C) (k : ℕ) :
    Summable fun n : ℕ => ((n:ℝ)+1)^k * tail B γ c C n := by
  have hB₀ : (0:ℝ) < B := Nat.cast_pos.mpr hB
  let a : ℝ := 1/(2*B)
  have ha : 0 < a := by positivity
  let d : ℝ := c * (1/(4*B))^γ
  have hd : 0 < d := by positivity
  let b := a*γ
  have hb : 0 < b := by positivity
  have hlim : Tendsto (fun n : ℕ => ((n:ℝ)^b)^((k+2:ℝ)/b) * Real.exp (-d * (n:ℝ)^b)) atTop (𝓝 0) :=
    (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero _ d hd).comp
      ((tendsto_rpow_atTop hb).comp tendsto_natCast_atTop_atTop)
  have hroot : Tendsto (fun n : ℕ => (n:ℝ)^a) atTop atTop := (tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop
  refine Summable.of_norm_bounded_eventually_nat (g := fun n : ℕ => 2^k * C * (1/(n:ℝ)^2))
    ((Real.summable_one_div_nat_pow.mpr one_lt_two).mul_left _) ?_
  filter_upwards [hlim.eventually (gt_mem_nhds one_pos),hroot.eventually_ge_atTop (2*B),eventually_ge_atTop 3]
    with n h₁ h₂ h₃
  have hn : (0:ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn₁ : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have ho : (n:ℝ)^a/(2*B) ≤ order B n := by
    have hf := Nat.lt_floor_add_one ((n:ℝ)^((1:ℝ)/(2*B)) / B)
    change (n:ℝ)^a / B < order B n + 1 at hf
    have e : (n:ℝ)^a/B = 2*((n:ℝ)^a/(2*B)) := by field_simp
    have h' : 1 ≤ (n:ℝ)^a/(2*B) := (one_le_div (by positivity)).mpr h₂
    linarith only [hf,e,h']
  have ho₀ : order B n ≠ 0 := by
    intro h
    rw [h,Nat.cast_zero] at ho
    exact absurd ho (not_le.mpr (by positivity))
  have hlog : 1 ≤ Real.log n := by
    rw [Real.le_log_iff_exp_le hn]
    have : (3:ℝ) ≤ n := by exact_mod_cast h₃
    linarith only [this,Real.exp_one_lt_d9]
  have hH : (n:ℝ)^a/(4*B) ≤ order B n * (Real.log n / 2) := by
    have := mul_le_mul ho (show (1:ℝ)/2 ≤ Real.log n / 2 by linarith only [hlog]) (by norm_num) (Nat.cast_nonneg _)
    refine le_trans (le_of_eq ?_) this
    field_simp
    norm_num
  have he : d * (n:ℝ)^b ≤ c * (order B n * (Real.log n / 2))^γ := by
    have := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hH hγ.le) hc.le
    refine le_trans (le_of_eq ?_) this
    rw [show (n:ℝ)^a/(4*B) = (n:ℝ)^a * (1/(4*B)) by ring,Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul hn.le]
    simp only [d,b]
    ring
  have hp : ((n:ℝ)^b)^((k+2:ℝ)/b) = (n:ℝ)^(k+2) := by
    rw [← Real.rpow_mul hn.le,mul_div_cancel₀ _ hb.ne',← Real.rpow_natCast]
    push_cast
    rfl
  rw [hp] at h₁
  have ht : 0 ≤ tail B γ c C n := by
    rw [tail,ite_eq_right ho₀]
    positivity
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (by positivity) ht),tail,ite_eq_right ho₀]
  have h₄ : ((n:ℝ)+1)^k ≤ 2^k * (n:ℝ)^k := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by linarith only [hn₁]) k
  have h₅ : Real.exp (-(c * (order B n * (Real.log n / 2))^γ)) ≤ Real.exp (-d * (n:ℝ)^b) :=
    Real.exp_le_exp.mpr (by linarith only [he])
  have h₆ : (n:ℝ)^k * Real.exp (-d * (n:ℝ)^b) ≤ 1/(n:ℝ)^2 := by
    rw [le_div_iff₀ (by positivity)]
    refine le_trans (le_of_eq ?_) h₁.le
    rw [pow_add]
    ring
  calc
    _ ≤ (2^k * (n:ℝ)^k) * (C * Real.exp (-d * (n:ℝ)^b)) :=
      mul_le_mul h₄ (mul_le_mul_of_nonneg_left h₅ hC.le) (by positivity) (by positivity)
    _ = 2^k * C * ((n:ℝ)^k * Real.exp (-d * (n:ℝ)^b)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h₆ (by positivity)

/-- The bound depends on the growth and the order only. -/
theorem free_moment (hν : IsFreeBoundaryState betaChi ν) {B : ℕ} (hB : 1 ≤ B) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ r : ℕ in atTop, ∀ X : Ω → ℝ, IsBoundedObservable X → DependsOn X (box r : Set Site) →
      Grows ν B X → (∫ σ, |X σ|^k ∂(freeCube r).toMeasure) ≤ C := by
  obtain ⟨γ,c,C,hγ,_,hc,hC,h⟩ := reverseMoment_of_twist hν Current.bounded_twist
  have hs := summable_tail hB hγ hc hC k
  have h₀ (n : ℕ) : 0 ≤ tail B γ c C n := by
    unfold tail
    split
    · exact zero_le_one
    · positivity
  have h₁ (n : ℕ) : 0 ≤ ((n:ℝ)+1)^k * tail B γ c C n := mul_nonneg (by positivity) (h₀ n)
  refine ⟨∑' n : ℕ, ((n:ℝ)+1)^k * tail B γ c C n,tsum_nonneg h₁,?_⟩
  filter_upwards [h] with r hr X hX hd hg
  let π := freeCube r
  obtain ⟨K,hK⟩ := hX.2
  obtain ⟨N,hN⟩ := exists_nat_ge K
  let S (n : ℕ) := {σ | (n:ℝ) ≤ |X σ|}
  have hS (n : ℕ) : MeasurableSet (S n) := measurableSet_le measurable_const hX.1.abs
  have hp (n : ℕ) : π.toMeasure.real (S n) ≤ tail B γ c C n := by
    by_cases hn : order B n = 0
    · rw [tail,ite_eq_left hn]
      exact measureReal_le_one
    rw [tail,ite_eq_right hn]
    have hn₁ : 1 ≤ n := by
      by_contra hh
      have : n = 0 := by omega
      subst this
      apply hn
      have : ((0:ℕ):ℝ)^((1:ℝ)/(2*B)) = 0 := by
        rw [Nat.cast_zero,Real.zero_rpow (by have : (0:ℝ) < B := Nat.cast_pos.mpr hB; positivity)]
      rw [order,this,zero_div,Nat.floor_zero]
    have hlog : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn₁)
    have key := hr ((S n).indicator 1) (measurable_one.indicator (hS n)) (fun σ τ he => by
        have := hd he
        simp only [Set.indicator,S,Set.mem_ofPred_eq,this,Pi.one_apply]) (fun σ => by
        by_cases hh : σ ∈ S n
        · rw [Set.indicator_of_mem hh]
          exact ⟨zero_le_one,le_rfl⟩
        · rw [Set.indicator_of_notMem hh]
          exact ⟨le_rfl,zero_le_one⟩) (order B n * (Real.log n / 2)) (by positivity)
      (by
        rw [integral_indicator_one (hS n)]
        exact rare hB hn₁ hX hg hn)
    rwa [integral_indicator_one (hS n)] at key
  have hpt (σ : Ω) : |X σ|^k ≤ ∑ n ∈ Finset.range (N+1), ((n:ℝ)+1)^k * (S n).indicator 1 σ := by
    let m := ⌊|X σ|⌋₊
    have hm : m ∈ Finset.range (N+1) := by
      rw [Finset.mem_range]
      have := Nat.floor_le_of_le ((hK σ).trans hN)
      omega
    refine le_trans ?_ (Finset.single_le_sum (f := fun n : ℕ => ((n:ℝ)+1)^k * (S n).indicator 1 σ)
      (fun n _ => mul_nonneg (by positivity) (Set.indicator_nonneg (fun _ _ => zero_le_one) σ)) hm)
    have h₂ : σ ∈ S m := show (m:ℝ) ≤ |X σ| from Nat.floor_le (abs_nonneg _)
    change _ ≤ ((m:ℝ)+1)^k * (S m).indicator 1 σ
    rw [Set.indicator_of_mem h₂,Pi.one_apply,mul_one]
    exact pow_le_pow_left₀ (abs_nonneg _) (Nat.lt_floor_add_one _).le k
  have hi (n : ℕ) : Integrable (fun σ => ((n:ℝ)+1)^k * (S n).indicator (1 : Ω → ℝ) σ) π.toMeasure :=
    ((integrable_const (1:ℝ)).indicator (hS n)).const_mul _
  refine (integral_mono_of_nonneg (.of_forall fun σ => pow_nonneg (abs_nonneg _) k)
    (integrable_finsetSum _ fun n _ => hi n) (.of_forall hpt)).trans ?_
  rw [integral_finsetSum _ fun n _ => hi n]
  refine le_trans (Finset.sum_le_sum fun n _ => ?_) (hs.sum_le_tsum (Finset.range (N+1)) fun n _ => h₁ n)
  rw [integral_const_mul,integral_indicator_one (hS n)]
  exact mul_le_mul_of_nonneg_left (hp n) (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Pinned
