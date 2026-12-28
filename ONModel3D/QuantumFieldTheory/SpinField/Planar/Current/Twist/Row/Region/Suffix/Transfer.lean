module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Region.Suffix.Definition
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Range.Record

/-! The outer and inner tests may ask for different intact
enlargements. A fixed ratio of radii allows the original price
to be transferred to any other fixed enlargement. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Region.Suffix

open Filter MeasureTheory NonGaussian Threshold StatisticalMechanics PhaseDiagram
open PhaseDiagram.Threshold (Side Cube)
open Scaling.Thermal Scaling.Thermal.Length
open Bridge (response response_mono)
open Weak (ghost level erase)
open Weak.Choose (width)
open Critical (slidingConstant slidingConstant_pos)
open Jump (premium premium_pos coverPrice)
open Region.Interval (value value_ge)
open NonGaussian.Budget (dyadicLog)

variable {P : Side} {l L B r s t : ℕ} {K α : ℝ}
  {ν : ProbabilityMeasure (SpinConfiguration 2)}

theorem change (ht : 1 ≤ t) (hL : 6 ≤ L) (hl : 4 ≤ l) (hr : r < L)
    (hw : width L * t ≤ s) (hB : 6 ≤ B)
    (hC : 54 * slidingConstant * Weak.Lower.expense ≤ B) (hb : B*t ≤ s)
    (hK : 0 ≤ K) (hP : 2*(4*s) < P.val) (htest : Uniform P K r t) :
    Uniform P (coverPrice L betaChi K s t) l s := by
  intro o S hS q hq y hy h hh v hv hv' f hf hf' hcap
  let Q := Source.table q v
  have hβ : betaChi ∈ Set.Ioc (0:ℝ) betaChi := ⟨betaChi_pos,le_rfl⟩
  have hp := ball_mono o (Nat.mul_le_mul_right s hl)
  have hclear : Fresh (ball (4*s) o) (Q ∘ some) :=
    ⟨hq.1,hq.2.1,fun i hi => hq.2.2 i (hp hi)⟩
  have ht₀ : 6*t ≤ s := (Nat.mul_le_mul_right _ hB).trans hb
  have hu : 0 ≤ Q := Source.table_nonneg hq.1 hv.le
  have he : Weak.target (position o) 0 s = Source.physical (fun i => i ∈ ball s o) := by
    funext i
    cases i with
    | none => rfl
    | some i =>
      change (position o i-0 ∈ box s) = _
      rw [sub_zero]
      exact propext mem_iff.symm
  rw [← he]
  refine Jump.grid (r := Q) (graph P) y S hh (place o) (position o) hβ ht hL hw
    (fun hi => hy (ball_mono o (Nat.mul_le_mul_right s (by omega : 3 ≤ l)) (mem_iff.mpr hi)))
    (position_step (by omega : 2*(2*s+1) < P.val) o) hu hK hf.le ?_
  rintro z hz (_|j) u he'
  · exact he'.entered.inside.elim
  have hx : u none = 0 := by rw [he'.clean]; simp [erase]
  rw [Jump.restore_table,Jump.physical_target,Jump.erase_mean _ _ _ _ hx]
  refine htest.field ht hP hr hL (Jump.widths hw).1 hz (hS.mono_right hp) hclear
    he' h hh v hv hv' f hf (hf'.trans (mul_le_mul_of_nonneg_right
      (Jump.level_le hβ ht hB hC hb) (Real.sqrt_nonneg _))) ?_
  intro i hi
  have hle : Source.table (u ∘ some) (Q none) ≤ Q := by
    rw [← Jump.restore_table]
    exact (Jump.reset_nonneg hu he'.entered.nonnegative he'.entered.decrease).2.1
  exact (response_mono _ hle _ _).trans
    (hcap _ (mem_iff.mpr (Jump.tile_subset ht₀ hz (Jump.mem_tile.mpr hi))))


theorem ratio (hl : 4 ≤ l) (hr : 4 ≤ r) :
    ∃ R : ℕ, 1 ≤ R ∧ ∃ A : ℝ, 1 ≤ A ∧ ∀ s t : ℕ, 1 ≤ t →
      R*t ≤ s → s ≤ (2*R)*t → price l s ≤ A*price r t := by
  obtain ⟨B,hB,hC⟩ := Weak.Lower.exists_ratio
  let L := r+2
  let R := max B (width L)
  have hR : 1 ≤ R := by unfold R; omega
  let V := (↑(2*R:ℕ):ℝ)^2 * slidingConstant
  refine ⟨R,hR,max 1 (686 * premium L * V),le_max_left ..,?_⟩
  intro s t ht h₀ h₁
  have hr' : 1 ≤ r := by omega
  have hp := price_ge hr' t
  have he : price l s ≤ max 1 (coverPrice L betaChi (2*price r t) s t) := by
    refine price_le ?_
    filter_upwards [twice hr' t,Susceptibility.Kernel.tendsto_side.eventually
      (eventually_gt_atTop (2*(4*s)))] with P htest hP
    exact change ht (by unfold L; omega) hl (by unfold L; omega)
      ((Nat.mul_le_mul_right _ (le_max_right ..)).trans h₀) hB hC
      ((Nat.mul_le_mul_right _ (le_max_left ..)).trans h₀) (by positivity) hP htest
  refine he.trans (max_le (one_le_mul_of_one_le_of_one_le (le_max_left ..) hp) ?_)
  have ht' : t ≤ s := (Nat.le_mul_of_pos_left _ hR).trans h₀
  have hβ : betaChi ∈ Set.Ioc 0 betaChi := ⟨betaChi_pos,le_rfl⟩
  have hX := positive hβ t
  have hY := positive hβ s
  have hq : X betaChi s/X betaChi t ≤ V :=
    (div_le_iff₀ hX).mpr ((Length.mono hβ h₁).trans (Jump.scale hβ ht (by omega)))
  have hs := Nat.cast_pos (α := ℝ) |>.mpr (ht.trans ht')
  have hP := premium_pos L
  unfold coverPrice
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right ..) (zero_le_one.trans hp))
  exact (mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left
    ((div_le_one hs).mpr (Nat.cast_le.mpr ht')) (by positivity : 0 ≤ 343*premium L))
      hq (by positivity) (by positivity)) (show 0 ≤ 2*price r t by positivity)).trans_eq
    (by ring)

theorem of_price (hν : IsFreeBoundaryState betaChi ν) (hl : 4 ≤ l)
    (h : ∀ t : ℕ, 1 ≤ t → price l t ≤ K) : SingleRoot ν := by
  have hl' : 1 ≤ l := by omega
  have hh := (price_ge hl' 1).trans (h 1 le_rfl)
  exact (tests hν hl (by linarith : 0 < K+1)
    (fun t ht => above_price hl' ((h t ht).trans_lt (lt_add_one _)))).root hν

theorem dyadic (hl : 4 ≤ l) (hr : 4 ≤ r) (h : ∀ n, logPrice r n ≤ K) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ s : ℕ, 1 ≤ s → price l s ≤ A := by
  obtain ⟨R,hR,A,hA,ha⟩ := ratio hl hr
  have hβ : betaChi ∈ Set.Ioc 0 betaChi := ⟨betaChi_pos,le_rfl⟩
  let M := max 1 (343 * X betaChi R)
  refine ⟨max M (A * (2:ℝ)^K),(le_max_left ..).trans (le_max_left ..),?_⟩
  intro s hs
  by_cases hh : R ≤ s
  · let j := Nat.log 2 (s/R)
    have h₀ : R * 2^j ≤ s := by
      rw [mul_comm,← Nat.le_div_iff_mul_le hR]
      exact Nat.pow_log_le_self 2 (show s/R ≠ 0 by have := Nat.div_pos hh hR; omega)
    have h₁ : s ≤ (2*R) * 2^j := by
      have hdiv := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (s/R)
      rw [Nat.div_lt_iff_lt_mul hR,pow_succ'] at hdiv
      exact hdiv.le.trans_eq (by unfold j; ring)
    have hu : value r j ≤ (2:ℝ)^K := by
      have hv := zero_lt_one.trans_le (value_ge (by omega : 1 ≤ r) j)
      have ht := Real.rpow_le_rpow_of_exponent_le one_le_two (h j)
      rwa [logPrice,Real.rpow_logb two_pos (by norm_num) hv] at ht
    have hpos := zero_le_one.trans hA
    exact (ha _ _ (one_le_pow₀ one_le_two) h₀ h₁).trans
      ((mul_le_mul_of_nonneg_left hu hpos).trans (le_max_right ..))
  exact (price_upper (by omega : 1 ≤ l) hs).trans ((max_le_max le_rfl
    (mul_le_mul_of_nonneg_left (Length.mono hβ (le_of_not_ge hh)) (by norm_num))).trans
      (le_max_left ..))

theorem root (hν : IsFreeBoundaryState betaChi ν) (hl : 4 ≤ l)
    (h : ∀ n, logPrice l n ≤ K) : SingleRoot ν := by
  obtain ⟨_,_,hc⟩ := dyadic hl hl h
  exact of_price hν hl hc


local notation "χ" => dyadicLog (X betaChi)

theorem Control.transfer (h : Control r α) (hl : 4 ≤ l) (hr : 4 ≤ r) (hα : 0 ≤ α) :
    Control l α := by
  obtain ⟨R,hR,A,hA,ha⟩ := ratio hl hr
  let d := Nat.log 2 R + 1
  have h₀ : R ≤ 2^d := (Nat.lt_pow_succ_log_self (by decide) R).le
  have h₁ : 2^d ≤ 2*R := by
    unfold d
    rw [pow_succ']
    exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ (by omega))
  have hl' : 1 ≤ l := by omega
  have hr' : 1 ≤ r := by omega
  have hg := dyadic_upper (β := betaChi) ⟨betaChi_pos,le_rfl⟩
  intro ε hε
  obtain ⟨K,hK⟩ := h _ hε
  let T := 2*(d:ℝ)+Real.logb 2 slidingConstant
  refine ⟨max (Real.logb 2 ((128:ℝ)^d * value l 0)) (Real.logb 2 A+K+ε*T),?_⟩
  intro n D hD
  have hp := zero_lt_one.trans_le (value_ge hl' n)
  by_cases hd : d ≤ n
  · let m := n-d
    have hm : m ≤ n := Nat.sub_le _ _
    have he : m+d = n := Nat.sub_add_cancel hd
    have hpow : (2:ℕ)^n = 2^d * 2^m := by rw [← pow_add,add_comm d,he]
    have hy : value l n ≤ A * value r m := ha _ _ (one_le_pow₀ one_le_two)
      (by rw [hpow]; exact Nat.mul_le_mul_right _ h₀)
      (by rw [hpow]; exact Nat.mul_le_mul_right _ h₁)
    have hu := Real.logb_le_logb_of_le one_lt_two hp hy
    rw [Real.logb_mul (by positivity) (by have := value_ge hr' m; positivity)] at hu
    have hv : logPrice r m ≤ K + ε*(D+T) := by
      refine hK m (D+T) (fun i hi => ?_)
      have he' : (m:ℝ)+d = n := by exact_mod_cast he
      unfold T
      linarith only [he',hg hm,hD i (hi.trans hm),
        mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hm)
          (show 0 ≤ 1+3*α by positivity)]
    change _ ≤ Real.logb 2 A + logPrice r m at hu
    exact hu.trans ((add_le_add le_rfl hv).trans
      (le_trans (le_of_eq (by ring)) (add_le_add (le_max_right ..) le_rfl)))
  have hv := (Region.Interval.value_le hl' (Nat.zero_le n)).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega : n-0 ≤ d))
      (zero_le_one.trans (value_ge hl' _)))
  have ht : 0 ≤ D := by linarith only [hD n le_rfl]
  exact (Real.logb_le_logb_of_le one_lt_two hp hv).trans
    ((le_max_left ..).trans (le_add_of_nonneg_right (mul_nonneg hε.le ht)))

theorem Control.regular (h : Control r α)
    {C : ℝ} (hC : 0 < C) (hl : 4 ≤ l) (hr : 4 ≤ r)
    (hx : ∀ n, Charge.Regular (X betaChi) (1+3*α) C (2^n)) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ s : ℕ, 1 ≤ s → price l s ≤ A := by
  obtain ⟨U,hu⟩ := h _ one_pos
  have hβ : betaChi ∈ Set.Ioc 0 betaChi := ⟨betaChi_pos,le_rfl⟩
  refine dyadic (K := U + 1 * Real.logb 2 C) hl hr (fun n => hu n _ ?_)
  intro i hi
  have he := Long.Range.regular_log (ρ := -(1+3*α)) (Length.positive hβ)
    hC (by rw [neg_neg]; exact hx n) hi
  linarith only [he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Region.Suffix
