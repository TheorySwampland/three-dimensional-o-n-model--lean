module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Region.Interval.Double
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Region.Record
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote.Screen.Regular
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Region.Start

/-! On an interval starting at an ordinary scale, the relevant
record compares prices only back to that starting scale. Its growth
pays the terminal cost in units of the length of the interval. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Region.Interval

open NonGaussian (betaChi)
open NonGaussian.Threshold (betaChi_pos)
open NonGaussian.Charge (Regular)
open Scaling.Thermal.Length

def value (l j : ℕ) := price l (2^j)

structure Peak (l i n : ℕ) (δ : ℝ) : Prop where
  le : i ≤ n
  high : 1 < value l n
  before : ∀ j : ℕ, i ≤ j → j ≤ n → value l j ≤ ((2:ℝ)^j / 2^n)^δ * value l n

variable {l i n j m : ℕ} {δ C η : ℝ}

theorem value_ge (hl : 1 ≤ l) (j : ℕ) : 1 ≤ value l j := price_ge hl _

theorem value_le (hl : 1 ≤ l) (hi : i ≤ n) :
    value l n ≤ (128:ℝ)^(n-i) * value l i := by
  induction n, hi using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have hh : value l (n+1) ≤ 128 * value l n := by
      rw [value,pow_succ']
      exact price_double hl _
    refine hh.trans ((mul_le_mul_of_nonneg_left ih (by norm_num)).trans_eq ?_)
    rw [Nat.succ_sub hn,pow_succ',mul_assoc]

theorem quotient (hi : i ≤ n) :
    (2:ℝ)^n / 2^i = (2:ℝ)^(n-i) := by
  rw [div_eq_iff (by positivity),← pow_add,Nat.sub_add_cancel hi]

theorem Peak.lower (h : Peak l i n δ) (hl : 1 ≤ l) (hj : i ≤ j) (hj' : j ≤ n) :
    ((2:ℝ)^(n-j))^δ ≤ value l n / value l j := by
  have hv := zero_lt_one.trans_le (value_ge hl j)
  have he := h.before j hj hj'
  rw [← quotient hj',le_div_iff₀ hv]
  rw [← inv_div,Real.inv_rpow (by positivity),le_inv_mul_iff₀ (by positivity)] at he
  exact he

theorem Peak.power (h : Peak l i n δ) (hl : 1 ≤ l) :
    ((2:ℝ)^(n-i))^δ ≤ value l n := by
  have hv := value_ge hl i
  exact (h.lower hl le_rfl h.le).trans
    (div_le_self (zero_le_one.trans h.high.le) hv)

theorem criterion (hl : 1 ≤ l) (hδ : 0 ≤ δ)
    (hi : i ≤ n) (h : ∀ j ≤ n, Peak l i j δ → j-i ≤ m) :
    value l n ≤ (128:ℝ)^m * ((2:ℝ)^(n-i))^δ * value l i := by
  let f (j : ℕ) := value l j / ((2:ℝ)^j)^δ
  obtain ⟨j,hj,hbest⟩ := Finset.exists_max_image (Finset.Icc i n) f
    ⟨n,Finset.mem_Icc.mpr ⟨hi,le_rfl⟩⟩
  obtain ⟨h₀,h₁⟩ := Finset.mem_Icc.mp hj
  have hv := value_ge hl i
  have hk := one_le_pow₀ (n := m) (by norm_num : (1:ℝ) ≤ 128)
  have he (k : ℕ) (hki : i ≤ k) (hkn : k ≤ n) :
      value l k ≤ ((2:ℝ)^k / 2^j)^δ * value l j := by
    have hx := hbest k (Finset.mem_Icc.mpr ⟨hki,hkn⟩)
    rw [Real.div_rpow (by positivity) (by positivity)]
    exact ((div_le_iff₀ (by positivity : 0 < ((2:ℝ)^k)^δ)).mp hx).trans_eq
      (by unfold f; ring)
  have hu : value l j ≤ (128:ℝ)^m * value l i := by
    by_cases hhigh : 1 < value l j
    · have h₃ := h j h₁ ⟨h₀,hhigh,fun k hki hkj => he k hki (hkj.trans h₁)⟩
      exact (value_le hl h₀).trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by norm_num) h₃) (zero_le_one.trans hv))
    exact (le_of_not_gt hhigh).trans (one_le_mul_of_one_le_of_one_le hk hv)
  refine (he n hi le_rfl).trans ?_
  rw [quotient h₁]
  exact (mul_le_mul (Real.rpow_le_rpow (by positivity) (pow_le_pow_right₀ one_le_two
    (Nat.sub_le_sub_left h₀ n)) hδ) hu (zero_le_one.trans (value_ge hl j))
    (by positivity)).trans_eq (by ring)


open Jump (coverPrice premium premium_pos)
open Weak.Choose (width)
open Critical (slidingConstant slidingConstant_pos)

theorem Peak.physical (h : Peak l i n δ)
    (hij : i ≤ j) (hjn : j ≤ n) {L B : ℕ}
    (hl : 4 ≤ l) (hL : 6 ≤ L) (hl' : l < L)
    (hw : width L * 2^j ≤ 2^n) (hB : 6 ≤ B)
    (hC : 54 * slidingConstant * Weak.Lower.expense ≤ B) (hb : B*2^j ≤ 2^n) :
    X betaChi (2^j) ≤ (686 * premium L) *
      ((↑(2^j:ℕ):ℝ) / (↑(2^n:ℕ):ℝ))^(1+δ) * X betaChi (2^n) := by
  have hβ : betaChi ∈ Set.Ioc 0 betaChi := ⟨betaChi_pos,le_rfl⟩
  have hv := positive hβ (2^j)
  have hwX := positive hβ (2^n)
  have hh := premium_pos L
  have he := grid_bound (one_le_pow₀ one_le_two) hL hl hl' hw hB hC hb
  have h₀ := (le_max_iff.mp he).resolve_left h.high.not_ge
  have hm : price l (2^j) ≤ ((↑(2^j:ℕ):ℝ) / (↑(2^n:ℕ):ℝ))^δ * price l (2^n) := by
    rw [Nat.cast_pow,Nat.cast_pow,Nat.cast_two]
    exact h.before j hij hjn
  rw [coverPrice] at h₀
  rw [Real.rpow_add (by positivity),Real.rpow_one]
  apply le_of_mul_le_mul_right _ (zero_lt_one.trans h.high)
  rw [mul_comm (X betaChi (2^j))]
  refine (mul_le_mul_of_nonneg_right h₀ hv.le).trans ?_
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hm zero_le_two) (by positivity)) hv.le).trans_eq ?_
  unfold value
  field_simp
  ring

theorem transfer (hl : 4 ≤ l) (hδ : 0 ≤ δ) (hη : δ ≤ η) (hC : 1 ≤ C) :
    ∃ D : ℕ, ∃ U : ℝ, 1 ≤ U ∧ ∀ i n : ℕ, i+D ≤ n →
      Regular (X betaChi) (1+η) C (2^i) → Peak l i n δ →
      Regular (X betaChi) (1+δ) U (2^n) := by
  obtain ⟨B,hB,hB'⟩ := Weak.Lower.exists_ratio
  let L := l+2
  let R := max B (width L)
  let D := Nat.clog 2 R
  have hR : 2 ≤ R := (by omega : 2 ≤ B).trans (le_max_left ..)
  have hR' : 1 ≤ (R:ℝ) := Nat.one_le_cast.mpr (by omega)
  have hβ : betaChi ∈ Set.Ioc 0 betaChi := ⟨betaChi_pos,le_rfl⟩
  have hP := premium_pos L
  have hCp := zero_lt_one.trans_le hC
  refine ⟨D,max ((R:ℝ)^(1+δ)) (4*slidingConstant*(C*(686*premium L))),
    (Real.one_le_rpow hR' (by positivity)).trans (le_max_left ..),?_⟩
  intro i n hgap hstart h
  have h₀ : R * 2^i ≤ 2^n := by
    refine (Nat.mul_le_mul_right _ (Nat.le_pow_clog (by decide : 1 < 2) R)).trans ?_
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by unfold D at hgap; omega)
  have h₁ (k : ℕ) (hik : i ≤ k) (hkn : k ≤ n) (hk : R * 2^k ≤ 2^n) :=
    h.physical hik hkn hl (by unfold L; omega : 6 ≤ L) (by unfold L; omega)
      ((Nat.mul_le_mul_right _ (le_max_right ..)).trans hk) hB hB'
      ((Nat.mul_le_mul_right _ (le_max_left ..)).trans hk)
  refine Remote.Screen.regular hβ (by positivity) hR ?_
  intro j hj hr
  have hx := positive hβ (2^n)
  by_cases hji : i ≤ j
  · refine (h₁ j hji hj.le hr).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (by positivity) hC)
        (by positivity)) hx.le)
  have hle : (2:ℕ)^j ≤ 2^i := Nat.pow_le_pow_right (by decide) (by omega)
  have hy := positive hβ (2^i)
  have h₂ := hstart (2^j) (one_le_pow₀ one_le_two) hle
  have h₃ := Real.rpow_le_rpow_of_exponent_ge
    (by positivity : 0 < (↑(2^j:ℕ):ℝ)/(↑(2^i:ℕ):ℝ))
    ((div_le_one (by positivity)).mpr (Nat.cast_le.mpr hle)) (add_le_add (le_refl 1) hη)
  refine h₂.trans ((mul_le_mul (mul_le_mul_of_nonneg_left h₃ hCp.le)
    (h₁ i le_rfl h.le h₀) hy.le (by positivity)).trans_eq ?_)
  rw [show (↑(2^j:ℕ):ℝ)/(↑(2^n:ℕ):ℝ) =
    ((↑(2^j:ℕ):ℝ)/(↑(2^i:ℕ):ℝ))*((↑(2^i:ℕ):ℝ)/(↑(2^n:ℕ):ℝ)) by field_simp,
    Real.mul_rpow (by positivity) (by positivity)]
  ring


open Filter NonGaussian
open NonGaussian.Budget (IsRecord dyadicLog)

variable {α a : ℝ}

theorem start (hl : 4 ≤ l) (hα : 0 < α) (hαδ : α < δ) (hη : δ ≤ η)
    (hC : 1 ≤ C) (ha : 0 < a) (ha' : a ≤ 1) :
    ∃ c : ℝ, 0 < c ∧ ∃ D : ℕ, ∀ i n : ℕ, i+D ≤ n →
      Regular (X betaChi) (1+η) C (2^i) → Peak l i n δ →
      let N := ⌊a*((n-i:ℕ):ℝ)⌋₊
      ∃ m, i ≤ m ∧ n-N ≤ m ∧ m ≤ n ∧ c * (N:ℝ) ≤ ((n-m:ℕ):ℝ) ∧
        IsRecord (dyadicLog (X betaChi)) (1+α) m ∧
        ((2:ℝ)^(n-m))^δ ≤ value l n / value l m := by
  obtain ⟨D,U,hU,hu⟩ := transfer hl (hα.trans hαδ).le hη hC
  have hβ : betaChi ∈ Set.Ioc 0 betaChi := ⟨betaChi_pos,le_rfl⟩
  have hg := dyadic_upper hβ
  have hc := hg.nonneg
  have hε := sub_pos.mpr hαδ
  have hlim := (tendsto_natCast_atTop_atTop.comp (tendsto_nat_floor_mul_atTop a ha)).const_mul_atTop
    (half_pos hε)
  obtain ⟨d,hd⟩ := eventually_atTop.1 (hlim.eventually_ge_atTop
    (Real.logb 2 U + (2+Real.logb 2 slidingConstant)))
  refine ⟨((δ-α)/2)/(2+Real.logb 2 slidingConstant),by positivity,max D d,?_⟩
  intro i n hi hs h N
  have h₀ : N ≤ n-i := by
    apply Nat.cast_le (α := ℝ) |>.mp
    exact (Nat.floor_le (by positivity : 0 ≤ a*((n-i:ℕ):ℝ))).trans
      (mul_le_of_le_one_left (Nat.cast_nonneg _) ha')
  have hr := hu i n (by omega) hs h
  have h₁ : ∀ j ≤ n, dyadicLog (X betaChi) j - ((1+α)+(δ-α))*j ≤
      dyadicLog (X betaChi) n - ((1+α)+(δ-α))*n + Real.logb 2 U := by
    intro j hj
    have ht := Long.Range.regular_log (ρ := -(1+δ)) (Scaling.Thermal.Length.positive hβ)
      (zero_lt_one.trans_le hU) (by rw [neg_neg]; exact hr) hj
    linarith only [ht]
  obtain ⟨m,hm,hm',hc',he⟩ :=
    select hg (by positivity) hε h₁ (h₀.trans (Nat.sub_le ..)) (hd (n-i) (by omega))
  exact ⟨m,by omega,hm,hm',hc',he,h.lower (by omega) (by omega) hm'⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Region.Interval
end
