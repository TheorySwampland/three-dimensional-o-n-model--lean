module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Segment.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Region.Record

/-! Evaluate the product of the actual retention factors in the
single-root comparison. Only the last change of scale is rounded
from a physical radius down to its dyadic predecessor. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Segment

open Filter NonGaussian Budget StatisticalMechanics.PhaseDiagram
open Scaling.Thermal.Length (X)
open Critical (slidingConstant slidingConstant_pos)

variable {δ α τ A B D U ε : ℝ} {l s n m k k₀ J I g : ℕ} {L : List Budget.Segment}
local notation "χ" => dyadicLog (X betaChi)
local notation "ν" => XY.freeState betaChi

private theorem telescoped (hL : Admissible χ α k₀ k J n L)
    (he : ∀ b ∈ L, b.long = true) (I : ℕ) (τ : ℝ) :
    ((L.drop I).map (Long.cost ν τ k)).prod = (2:ℝ)^(-totalCost χ 0 τ (L.drop I)) := by
  exact product NonGaussian.Threshold.free_at_chi (hL.sublist (List.drop_sublist I L))
    (fun b h => he _ ((List.drop_sublist I L).subset h)) _

private theorem ratio (hs : 1 ≤ s) (m : ℕ) :
    let n := Nat.log 2 s
    (↑(2^m:ℕ):ℝ) / s * (X betaChi s / X betaChi (2^m)) ≤
      (4 * slidingConstant) * (2:ℝ)^(χ n - χ m - ((n:ℝ)-m)) := by
  let n := Nat.log 2 s
  let r := (2:ℕ)^n
  have hr : 1 ≤ r := one_le_pow₀ one_le_two
  have hrs : r ≤ s := Nat.pow_log_le_self 2 (Nat.ne_of_gt hs)
  have hsr : s ≤ 2*r := by
    simpa only [r,n,pow_succ'] using (Nat.lt_pow_succ_log_self (by decide : 1 < 2) s).le
  have hb : betaChi ∈ Set.Ioc (0:ℝ) betaChi := ⟨NonGaussian.Threshold.betaChi_pos,le_rfl⟩
  have hX := Scaling.Thermal.Length.positive hb
  have hx : X betaChi s ≤ 4 * slidingConstant * X betaChi r :=
    (Scaling.Thermal.Length.mono hb hsr).trans (by
      simpa only [Nat.cast_ofNat,show (2:ℝ)^2 = 4 by norm_num] using
        Jump.scale hb hr (by decide : 1 ≤ 2))
  have hy := div_le_div_of_nonneg_left (Nat.cast_nonneg (α := ℝ) ((2:ℕ)^m))
    (Nat.cast_pos.mpr hr) (Nat.cast_le.mpr hrs)
  have hz := Real.rpow_logb two_pos (by norm_num : (2:ℝ) ≠ 1)
    (div_pos (hX (2^n)) (hX (2^m)))
  rw [← dyadicLog_sub hX] at hz
  refine (mul_le_mul hy (div_le_div_of_nonneg_right hx (hX _).le)
    (div_nonneg (hX _).le (hX _).le) (by positivity)).trans_eq ?_
  change _ = (4 * slidingConstant) * (2:ℝ)^(χ n - χ m - ((n:ℝ)-m))
  rw [Real.rpow_sub two_pos,hz,Real.rpow_sub two_pos,Real.rpow_natCast,Real.rpow_natCast]
  unfold r
  push_cast
  field_simp

theorem comparison (hs : 1 ≤ s) (hn : n = Nat.log 2 s)
    (hL : Admissible χ α k₀ k J (n-g) L) (he : ∀ b ∈ L, b.long = true)
    (hcost : χ n - χ m - ((n:ℝ)-m) + A * L.length - totalCost χ 0 τ (L.drop I) ≤
      (α+ε) * ((n:ℝ)-m))
    (hD : 0 ≤ D) (hU : U ≤ (2:ℝ)^(A * L.length))
    (h : B ≤ D * U * ((↑(2^m:ℕ):ℝ) / s) * (X betaChi s / X betaChi (2^m)) *
      ((L.drop I).map (Long.cost ν τ k)).prod) :
    B ≤ D * (4 * slidingConstant) * (2:ℝ)^((α+ε) * ((n:ℝ)-m)) := by
  have hb : betaChi ∈ Set.Ioc (0:ℝ) betaChi := ⟨NonGaussian.Threshold.betaChi_pos,le_rfl⟩
  have hX := Scaling.Thermal.Length.positive hb
  have hx := ratio hs m
  have hc := slidingConstant_pos
  dsimp only at hx
  rw [← hn] at hx
  have hu := Real.rpow_le_rpow_of_exponent_le (one_le_two : (1:ℝ) ≤ 2) hcost
  rw [Real.rpow_sub two_pos,Real.rpow_add two_pos] at hu
  rw [telescoped hL he I τ, mul_assoc (D*U)] at h
  refine h.trans ((mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left hU hD)
    hx (mul_nonneg (by positivity) (div_nonneg (hX _).le (hX _).le))
      (by positivity)) (by positivity)).trans ?_)
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hu (by positivity))
  rw [Real.rpow_neg two_pos.le]
  ring

theorem record_lower (hl : 1 ≤ l) (hs : Region.Record l s δ) (hδ : 0 ≤ δ)
    (hn : n = Nat.log 2 s) (hm : m ≤ n) :
    (2:ℝ)^(δ * ((n:ℝ)-m)) ≤ Region.price l s / Region.price l (2^m) := by
  let t := (2:ℕ)^m
  have ht : 1 ≤ t := one_le_pow₀ one_le_two
  have ht' : 0 < (t:ℝ) := Nat.cast_pos.mpr ht
  have hs' : 0 < (s:ℝ) := Nat.cast_pos.mpr hs.pos
  have hts : 2^n ≤ s := hn.symm ▸ Nat.pow_log_le_self 2 (Nat.ne_of_gt hs.pos)
  have hp := zero_lt_one.trans_le (Region.price_ge hl t)
  have he := hs.before t ht ((Nat.pow_le_pow_right (by decide) hm).trans hts)
  have hg : (2:ℝ)^((n:ℝ)-m) ≤ (s:ℝ)/t := by
    rw [Real.rpow_sub two_pos,Real.rpow_natCast,Real.rpow_natCast]
    simpa only [t,Nat.cast_pow,Nat.cast_two] using
      div_le_div_of_nonneg_right (Nat.cast_le.mpr hts) ht'.le
  rw [mul_comm δ,Real.rpow_mul two_pos.le]
  refine (Real.rpow_le_rpow (by positivity) hg hδ).trans ?_
  rw [le_div_iff₀ hp]
  rw [show (t:ℝ)/s = ((s:ℝ)/t)⁻¹ from (inv_div ..).symm,
    Real.inv_rpow (by positivity),← div_eq_inv_mul,le_div_iff₀' (by positivity)] at he
  exact he

theorem obstruction (hl : 1 ≤ l) (hs : Region.Record l s δ) (hδ : 0 ≤ δ)
    (hn : n = Nat.log 2 s) (hm : m ≤ n)
    (hL : Admissible χ α k₀ k J (n-g) L) (he : ∀ b ∈ L, b.long = true)
    (hcost : χ n - χ m - ((n:ℝ)-m) + A * L.length - totalCost χ 0 τ (L.drop I) ≤
      (α+ε) * ((n:ℝ)-m))
    (hD : 0 ≤ D) (hU : U ≤ (2:ℝ)^(A * L.length))
    (h : Region.price l s / Region.price l (2^m) ≤
      D * U * ((↑(2^m:ℕ):ℝ) / s) * (X betaChi s / X betaChi (2^m)) *
        ((L.drop I).map (Long.cost ν τ k)).prod) :
    (2:ℝ)^((δ-(α+ε)) * ((n:ℝ)-m)) ≤ D * (4 * slidingConstant) := by
  rw [sub_mul,Real.rpow_sub two_pos,div_le_iff₀ (by positivity)]
  exact (record_lower hl hs hδ hn hm).trans (comparison hs.pos hn hL he hcost hD hU h)

theorem bounded (hl : 1 ≤ l) (hδ : 0 ≤ δ)
    (he : ∀ᶠ s in atTop, ¬ Region.Record l s δ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ s : ℕ, 1 ≤ s → Region.price l s ≤ K * (s:ℝ)^δ := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp he
  by_contra! h
  let M := max 1 (343 * X betaChi N)
  have hM : 1 ≤ M := le_max_left ..
  have hu (K : ℝ) : ∃ t : ℕ, 1 ≤ t ∧ K * (t:ℝ)^δ < Region.price l t := by
    obtain ⟨t,ht,hp⟩ := h (max K 1) (le_max_right ..)
    exact ⟨t,ht,(mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity)).trans_lt hp⟩
  obtain ⟨s,hs,hp⟩ := Region.find_record l hδ hu M
  have hsN := le_of_not_ge (fun h => hN s h hs)
  have hb : betaChi ∈ Set.Ioc (0:ℝ) betaChi := ⟨NonGaussian.Threshold.betaChi_pos,le_rfl⟩
  have hh : Region.price l s ≤ M := (Region.price_upper hl hs.pos).trans
    (max_le_max le_rfl (mul_le_mul_of_nonneg_left
      (Scaling.Thermal.Length.mono hb hsN) (by norm_num)))
  exact hp.not_ge (hh.trans (le_mul_of_one_le_right (zero_le_one.trans hM)
    (Real.one_le_rpow (Nat.one_le_cast.mpr hs.pos) hδ)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Segment
