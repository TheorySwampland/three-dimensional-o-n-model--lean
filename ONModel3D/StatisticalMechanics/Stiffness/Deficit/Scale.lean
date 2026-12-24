module

public import ONModel3D.StatisticalMechanics.Stiffness.Deficit.Choice
public import ONModel3D.StatisticalMechanics.Stiffness.Deficit.Step
public import ONModel3D.StatisticalMechanics.Stiffness.Deficit.Iterate

/-! The gain per step is the inverse of the double logarithm of the angle, and the
errors are inverse squares of its logarithm. The steps then bring the pressure
increase to zero at zero angle, uniform-phase-diagram/ordering/deficit.md,
sections 3 and 4. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Deficit

open Filter PhaseDiagram
open FixedCenter.Large (bulkRate)
open FixedCenter.Large.Charge (rateBounded)
open Slab (fieldStiffness)
open scoped Topology

variable {N : ℕ+} {i j k : Fin N} {β : ℝ}


/-- One step in the double logarithm of the angle. -/
theorem exists_step (h3 : 3 ≤ N.val) (h4 : N.val ≤ 4) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hβ : 0 < β) (hz : spontaneousMagnetization N β = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ, 1 ≤ s → (1 + (1 / 4032) / s) *
      bulkRate β i j (Real.exp (-Real.exp (s + Real.log 6000))) ≤
        bulkRate β i j (Real.exp (-Real.exp s)) + C * Real.exp (-(2 * s)) := by
  obtain ⟨C, hC, hs⟩ := exists_column_step (N := N) (k := k) h3 h4 hij hik hjk hβ hz
  obtain ⟨C', hC', hb⟩ := Slab.exists_slab_bound (N := N) h3 h4 hij hβ
  refine ⟨C * 3131 + 2 * C', by positivity, fun s hs1 => ?_⟩
  have hs0 : 0 < s := one_pos.trans_le hs1
  let x := Real.exp s
  have hx : 1 ≤ x := Real.one_le_exp hs0.le
  have hx0 : 0 < x := one_pos.trans_le hx
  have hxs : Real.exp (-(2 * s)) = 1 / x^2 := by
    rw [Real.exp_neg, one_div, ← Real.exp_natCast_mul]
    norm_num
  have hB : Real.exp (s + Real.log 6000) = 6000 * x := by
    rw [Real.exp_add, Real.exp_log (by norm_num), mul_comm]
  obtain ⟨L, n, V, hn, hV, he, hlog, hV1⟩ := exists_column hx
  have h1 (c : ℝ) (hc : 0 ≤ c) : Real.exp (-(c * x)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  have h5 := hs L n (Real.exp (-x)) (Real.exp (-(3000 * x))) V hn (Real.exp_pos _)
    (by simpa using h1 1 zero_le_one) (Real.exp_pos _) (h1 3000 (by norm_num)) hV
  have h6 := (hb (Real.exp (-(6000 * x))) (Real.exp (-(3000 * x))) (Real.exp_pos _)
    (Real.exp_le_exp.mpr (by linarith only [hx0])) (h1 3000 (by norm_num))).2
  have h7 : (Real.exp (-(6000 * x)) / Real.exp (-(3000 * x)))^(2/3:ℝ) ≤ 1 / x^2 := by
    rw [← Real.exp_sub, ← Real.exp_mul, ← hxs]
    refine Real.exp_le_exp.mpr ?_
    have h8 : s ≤ x := by linarith only [Real.add_one_le_exp s]
    linarith only [h8, hx0]
  rw [hB, hxs]
  let G := bulkRate β i j (Real.exp (-(6000 * x)))
  have hG : 0 ≤ G := (rateBounded hβ.le hij).bulk_nonneg (Real.exp_pos _) (h1 6000 (by norm_num))
  obtain ⟨hρ, hρ1⟩ := Spectator.rate_bounds hV1
  have h8 : (1 / 4032) / s ≤ Spectator.rate V := by
    have h9 : 0 < 2 + Real.log V := by linarith only [Real.log_nonneg hV1]
    have h10 : Real.log (2 + Real.log V) ≤ 42 * s := by
      refine (Real.log_le_log h9 hlog).trans ?_
      rw [Real.log_mul (by norm_num) hx0.ne', Real.log_exp]
      have h11 := Real.log_le_sub_one_of_pos (show (0:ℝ) < 42 by norm_num)
      linarith only [h11, hs1]
    have h11 := (Spectator.scale_bounds hV1).1
    rw [Spectator.rate, div_div]
    refine one_div_le_one_div_of_le (by positivity) ?_
    linarith only [h10]
  have h9 : G ≤ fieldStiffness β i j (Real.exp (-(3000 * x))) + C' * (1 / x^2) :=
    h6.trans (add_le_add_right (mul_le_mul_of_nonneg_left h7 hC'.le) _)
  have h10 := mul_le_mul_of_nonneg_left h9 (by positivity : 0 ≤ 1 + Spectator.rate V)
  have h11 := mul_le_mul_of_nonneg_right h8 hG
  have h12 : Spectator.rate V * (C' * (1 / x^2)) ≤ C' * (1 / x^2) :=
    mul_le_of_le_one_left (by positivity) (hρ1.trans (by norm_num))
  have h13 := mul_le_mul_of_nonneg_left he hC.le
  have h14 : C * (3131 / x^2) = C * 3131 * (1 / x^2) := by ring
  change (1 + (1 / 4032) / s) * G ≤ _
  linarith only [h5, h10, h11, h12, h13, h14]

/-- At zero magnetization the normalized pressure increase vanishes at zero angle. -/
theorem tendsto_bulkRate_zero (h3 : 3 ≤ N.val) (h4 : N.val ≤ 4) (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) (hβ : 0 < β) (hz : spontaneousMagnetization N β = 0) :
    Tendsto (bulkRate β i j) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨C, hC, hs⟩ := exists_step (N := N) (k := k) h3 h4 hij hik hjk hβ hz
  have hr := rateBounded (N := N) hβ.le hij
  have h1 (s : ℝ) : 0 < Real.exp (-Real.exp s) ∧ Real.exp (-Real.exp s) ≤ 1 :=
    ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Real.exp_pos _).le)⟩
  have h2 := tendsto_of_step (G := fun s => bulkRate β i j (Real.exp (-Real.exp s)))
    (K := 2 * β) (s₀ := 1) (by norm_num : (0:ℝ) < 1 / 4032)
    (Real.log_pos (by norm_num : (1:ℝ) < 6000)) hC
    (fun s _ => hr.bulk_nonneg (h1 s).1 (h1 s).2) (fun s _ => hr.bulk_le (h1 s).1 (h1 s).2) hs
  have h5 : Tendsto (fun t : ℝ => Real.log (-Real.log t)) (𝓝[>] 0) atTop :=
    Real.tendsto_log_atTop.comp (tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero)
  refine (h2.comp h5).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
  simp only [Function.comp_apply]
  rw [Real.exp_log (neg_pos.mpr (Real.log_neg ht.1 ht.2)), neg_neg, Real.exp_log ht.1]

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Deficit
end
