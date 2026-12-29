module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Rank.Cut.Geometry
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Data.Nat.Log

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Fit the observation annuli within the outer radius and
absorb the resulting rank factor into a smaller power gain. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Rank

open Filter Finset
open scoped Topology

theorem scale_choice {s h i : ℕ} (hh : 1 ≤ h) (hi : i < Nat.log 32 (s/h)) :
    24*scale h i ≤ s ∧ h ≤ scale h i := by
  have ht : s/h ≠ 0 := fun hz => by simp [hz] at hi
  have hn : scale h (Nat.log 32 (s/h)) ≤ s := by
    simpa only [scale,mul_comm] using
      (Nat.le_div_iff_mul_le (Nat.lt_of_lt_of_le Nat.zero_lt_one hh)).mp (Nat.pow_log_le_self 32 ht)
  refine ⟨((Nat.mul_le_mul_right _ (by decide : 24 ≤ 32)).trans (scale_step h hi)).trans hn,?_⟩
  exact Nat.le_mul_of_pos_right h (by positivity : 0 < (32:ℕ)^i)

private theorem geometric_quadratic {q : ℝ} (hq : 0 ≤ q) (hq' : q < 1) :
    ∃ C ≥ (1:ℝ), ∀ n : ℕ, ((n:ℝ)+1)^2*q^n ≤ C := by
  let a (n : ℕ) := ((n:ℝ)+1)^2*q^n
  have hl : Tendsto a atTop (𝓝 0) := by
    have h₂ := tendsto_pow_const_mul_const_pow_of_lt_one 2 hq hq'
    have h₁ := tendsto_pow_const_mul_const_pow_of_lt_one 1 hq hq'
    have h₀ := tendsto_pow_const_mul_const_pow_of_lt_one 0 hq hq'
    refine (show Tendsto (fun n : ℕ => (n:ℝ)^2*q^n+2*((n:ℝ)^1*q^n)+(n:ℝ)^0*q^n) atTop
      (𝓝 0) from by simpa only [mul_zero,add_zero] using (h₂.add (h₁.const_mul 2)).add h₀).congr ?_
    intro n
    unfold a
    ring
  obtain ⟨m,hm⟩ := eventually_atTop.mp (hl.eventually_le_const zero_lt_one)
  refine ⟨1+∑ j ∈ range m, a j,le_add_of_nonneg_right (sum_nonneg fun _ _ => by unfold a; positivity),?_⟩
  intro n
  by_cases hn : m ≤ n
  · exact (hm n hn).trans (le_add_of_nonneg_right (sum_nonneg fun _ _ => by unfold a; positivity))
  · have hs := single_le_sum (f := a) (fun _ _ => by unfold a; positivity) (mem_range.mpr (by omega : n < m))
    exact hs.trans (le_add_of_nonneg_left zero_le_one)

theorem choice_power (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    0 < min (ε/2) (1/2) ∧ ∃ K ≥ (1:ℝ), ∀ {s h : ℕ}, 1 ≤ h → h ≤ s → ∀ {D : ℝ}, 0 ≤ D →
      let n := Nat.log 32 (s/h)
      16*((↑(n*k):ℝ)+1)^2*(D*((h:ℝ)/s)^(2+ε)+2*((1:ℝ)/32^4)^n) ≤
        K*(D+1)*((h:ℝ)/s)^(2+min (ε/2) (1/2)) := by
  let η := min (ε/2) (1/2)
  have hη : 0 < η := lt_min (by positivity) (by norm_num)
  have hη₁ : η ≤ ε/2 := min_le_left ..
  have hη₂ : η ≤ 1/2 := min_le_right ..
  have he : 0 < ε-η := by linarith only [hη₁,hε]
  have he' : 0 < 2-η := by linarith only [hη₂]
  let b : ℝ := 1/32
  let q := max (b^(ε-η)) (b^(2-η))
  have hb : 0 < b := by norm_num [b]
  have hb' : b < 1 := by norm_num [b]
  have hq : 0 ≤ q := (Real.rpow_nonneg hb.le _).trans (le_max_left ..)
  have hq' : q < 1 := max_lt (Real.rpow_lt_one hb.le hb' he) (Real.rpow_lt_one hb.le hb' he')
  obtain ⟨C,hC,hpoly⟩ := geometric_quadratic hq hq'
  let L := 16*((k:ℝ)+1)^2*C*(1+2*(32:ℝ)^3)
  refine ⟨hη,max 1 L,le_max_left ..,?_⟩
  intro s h hh hhs D hD
  dsimp only
  let n := Nat.log 32 (s/h)
  let t := (h:ℝ)/s
  let v := b^n
  have hh' : 0 < h := Nat.lt_of_lt_of_le Nat.zero_lt_one hh
  have hs' : 0 < (s:ℝ) := by exact_mod_cast hh'.trans_le hhs
  have ht : 0 < t := by unfold t; positivity
  have hv : 0 < v := pow_pos hb _
  have hdiv : s/h ≠ 0 := Nat.ne_of_gt ((Nat.one_le_div_iff hh').mpr hhs)
  have hLnat : 32^n*h ≤ s := (Nat.le_div_iff_mul_le hh').mp (Nat.pow_log_le_self 32 hdiv)
  have hUnat : s < 32^(n+1)*h := (Nat.div_lt_iff_lt_mul hh').mp
    (Nat.lt_pow_succ_log_self (by decide : 1 < 32) (s/h))
  have hL' : (32:ℝ)^n*h ≤ s := by exact_mod_cast hLnat
  have hU' : (s:ℝ) ≤ (32:ℝ)^(n+1)*h := by exact_mod_cast hUnat.le
  have hv' : v = ((32:ℝ)^n)⁻¹ := by simp only [v,b,one_div,inv_pow]
  have htv : t ≤ v := by
    unfold t
    rw [hv']
    apply (div_le_iff₀ hs').mpr
    rw [← div_eq_inv_mul]
    exact (le_div_iff₀ (by positivity)).mpr (by simpa only [mul_comm] using hL')
  have hvt : v ≤ 32*t := by
    rw [hv',show (32:ℝ)*t = (32*(h:ℝ))/s by simp only [t,mul_div_assoc]]
    apply (le_div_iff₀ hs').mpr
    rw [← div_eq_inv_mul]
    apply (div_le_iff₀ (by positivity)).mpr
    simpa only [pow_succ,mul_assoc,mul_left_comm,mul_comm] using hU'
  have hvq (a : ℝ) (ha : b^a ≤ q) : v^a ≤ q^n := by
    have hx : v^a = (b^a)^n := by
      dsimp only [v]
      rw [← Real.rpow_natCast,← Real.rpow_mul hb.le,mul_comm (n:ℝ),
        Real.rpow_mul hb.le,Real.rpow_natCast]
    rw [hx]
    exact pow_le_pow_left₀ (Real.rpow_nonneg hb.le _) ha _
  have hx : t^(2+ε) ≤ t^(2+η)*q^n := by
    rw [show 2+ε = (2+η)+(ε-η) by ring,Real.rpow_add ht]
    gcongr
    exact (Real.rpow_le_rpow ht.le htv he.le).trans (hvq _ (le_max_left ..))
  have hy : ((1:ℝ)/32^4)^n ≤ (32:ℝ)^3*t^(2+η)*q^n := by
    calc
      _ = v^(2+η)*v^(2-η) := by
        rw [← Real.rpow_add hv,show 2+η+(2-η)=4 by ring,Real.rpow_ofNat]
        unfold v b
        rw [← pow_mul,Nat.mul_comm n 4,pow_mul]
        rw [show ((1:ℝ)/32)^4 = 1/32^4 by rw [div_pow,one_pow]]
      _ ≤ ((32:ℝ)*t)^(2+η)*q^n :=
        mul_le_mul (Real.rpow_le_rpow hv.le hvt (by positivity)) (hvq _ (le_max_right ..))
          (Real.rpow_nonneg hv.le _) (Real.rpow_nonneg (by positivity) _)
      _ ≤ _ := by
        rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 32) ht.le]
        gcongr
        exact (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 32)
          (by linarith only [hη₂] : 2+η ≤ 3)).trans_eq (by rw [Real.rpow_ofNat])
  have hnk : ((↑(n*k):ℝ)+1)^2 ≤ ((k:ℝ)+1)^2*((n:ℝ)+1)^2 := by
    rw [← mul_pow,Nat.cast_mul]
    apply pow_le_pow_left₀ (by positivity)
    nlinarith only [Nat.cast_nonneg (α := ℝ) n,Nat.cast_nonneg (α := ℝ) k]
  have hcost : D*t^(2+ε)+2*((1:ℝ)/32^4)^n ≤
      (1+2*(32:ℝ)^3)*(D+1)*t^(2+η)*q^n := by
    calc
      _ ≤ D*(t^(2+η)*q^n)+2*((32:ℝ)^3*t^(2+η)*q^n) := by gcongr
      _ = (D+2*(32:ℝ)^3)*(t^(2+η)*q^n) := by ring
      _ ≤ _ := by
        rw [mul_assoc]
        gcongr
        nlinarith only [hD]
  change 16*((↑(n*k):ℝ)+1)^2*(D*t^(2+ε)+2*((1:ℝ)/32^4)^n) ≤
    max 1 L*(D+1)*t^(2+η)
  calc
    _ ≤ 16*(((k:ℝ)+1)^2*((n:ℝ)+1)^2)*((1+2*(32:ℝ)^3)*(D+1)*t^(2+η)*q^n) := by gcongr
    _ = (16*((k:ℝ)+1)^2*(1+2*(32:ℝ)^3)*(D+1)*t^(2+η))*(((n:ℝ)+1)^2*q^n) := by ring
    _ ≤ (16*((k:ℝ)+1)^2*(1+2*(32:ℝ)^3)*(D+1)*t^(2+η))*C := by gcongr; exact hpoly n
    _ = L*(D+1)*t^(2+η) := by unfold L; ring
    _ ≤ _ := by gcongr; exact le_max_right ..

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Rank
end
