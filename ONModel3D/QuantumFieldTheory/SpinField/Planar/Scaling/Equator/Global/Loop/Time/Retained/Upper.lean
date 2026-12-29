module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Retained.Budget
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Retained.Signal.Charges
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Solo.Side
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Bound.Disk
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Straight.Edge.Upper
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The time-smoothed shoulder estimate pays at most a quarter power
of the number of sides, using only the budget at the chosen center. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Retained.Upper

open Filter MeasureTheory Set Real StatisticalMechanics
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open UniqueCFT.Selection (timeKernel_nonneg)
open UniqueCFT.Selection.Loop
open Probe.Straight Window.Pulse UniqueCFT.Geometry.Polygon
open UniqueCFT.Selection.WingMotion
open NonGaussian (betaChi)
open Plane (entropy)


variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {α p A t : ℝ}

private theorem angle_bound {n : ℕ} (hn : 2 ≤ n) (hp : p ∈ Ioc (0:ℝ) (1/384)) :
    turn n ^ (-p) ≤ (n:ℝ)^(1/4:ℝ) := by
  have hl : 1 ≤ (n:ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  rw [turn,rpow_neg (by positivity),← inv_rpow (by positivity),inv_div]
  refine (rpow_le_rpow (by positivity)
    (div_le_self (Nat.cast_nonneg n) (by linarith only [pi_gt_three])) hp.1.le).trans ?_
  exact rpow_le_rpow_of_exponent_le hl (by linarith only [hp.2])

private theorem debit_price (hν : IsFreeBoundaryState betaChi ν) (ha : 0 < α)
    {n : ℕ} (hn : 2 ≤ n) (hb : turn n ∈ Ioc (0:ℝ) (1/2000000))
    (hp : p ∈ Ioc (0:ℝ) (1/384)) (h : Budget (entropy ν) α p t A)
    {C : ℝ} (hc : 0 ≤ C)
    (he : Estimate α t (Solo.error (entropy ν) (turn n))
      (C * (turn n^(1/8:ℝ) * (1 + smooth α (Tube.arm (entropy ν) 1) t) +
        smooth α (Solo.signal (entropy ν) (Solo.far (turn n))) t +
        smooth α (Solo.signal (entropy ν) (Solo.near (turn n))) t))) :
    Estimate α t (Side.debit (entropy ν) (turn n)) (C * (4099 * ((n:ℝ)^(1/4:ℝ) * A))) := by
  have hb' : turn n ∈ Ioc (0:ℝ) 1 := ⟨hb.1,by linarith only [hb.2]⟩
  have hh : 2*turn n ∈ Ioc (0:ℝ) (1/1000000) :=
    ⟨mul_pos two_pos hb.1,by linarith only [hb.2]⟩
  have hd : Side.debit (entropy ν) (turn n) = Solo.error (entropy ν) (turn n) := by
    funext s
    simp only [Side.debit,hh,ite_true,Solo.error]
  rw [hd]
  have hs := Plane.strip hν
  have hj := Signal.charges hs (Plane.reflection hν) ha (Prefix.straight hν ha t) hp hb'
  have ha₀ := zero_le_one.trans h.one
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hm := le_mul_of_one_le_left ha₀ (one_le_rpow hn' (by norm_num : (0:ℝ) ≤ 1/4))
  have hu := (mul_le_mul_of_nonneg_left (add_le_add h.one h.unit)
    (rpow_nonneg hb.1.le (1/8:ℝ))).trans
      (mul_le_of_le_one_left (add_nonneg ha₀ ha₀) (rpow_le_one hb.1.le hb'.2 (by norm_num)))
  have hk := hj.trans ((mul_le_mul_of_nonneg_left h.signal
    (mul_nonneg (by norm_num) (rpow_nonneg hb.1.le _))).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (angle_bound hn hp)
        (by norm_num : (0:ℝ) ≤ 4097)) ha₀))
  apply he.relax
  exact mul_le_mul_of_nonneg_left (by linarith only [hm,hu,hk]) hc

theorem bound (hν : IsFreeBoundaryState betaChi ν) (ha : 0 < α) (ha' : α < 1/64) :
    ∃ (C : ℝ) (n₀ : ℕ), 0 ≤ C ∧ ∀ n : ℕ, n₀ ≤ n →
      ∃ V : ℝ → ℝ, Measurable V ∧ (∀ s, 0 ≤ V s) ∧
        (∀ q s : ℝ, exp s < q → Edge.flow (entropy ν) n q s ≤ V s) ∧
        ∀ p ∈ Ioc (0:ℝ) (1/384), ∀ t A : ℝ, Budget (entropy ν) α p t A →
          Estimate α t V (C * (n:ℝ)^(1/4:ℝ) * A) := by
  obtain ⟨D,hD,hpair⟩ := Bound.pair hν
  obtain ⟨δ,C,hδ,hC,hc⟩ := Solo.Side.bound hν ha ha'
  let b := min δ (1/2000000)
  have hb : 0 < b := lt_min hδ (by norm_num)
  obtain ⟨k,hk⟩ := exists_nat_gt (π/b)
  refine ⟨16*C*4099+8*D,max 2 k,by positivity,?_⟩
  intro n hn
  obtain ⟨hn₂,hnk⟩ := max_le_iff.mp hn
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hq : turn n ≤ b :=
    (div_le_iff₀ (zero_lt_one.trans_le hn')).mpr
      (by rw [mul_comm]; exact (div_le_iff₀ hb).mp (hk.le.trans (Nat.cast_le.mpr hnk)))
  have hv : turn n ∈ Ioc (0:ℝ) (1/2000000) := ⟨turn_pos (by omega),hq.trans (min_le_right ..)⟩
  have hs := Plane.strip hν
  have hf := Plane.reflection hν
  have he := Probe.Straight.Side.exterior hν
  refine ⟨fun s => 16 * Side.debit (entropy ν) (turn n) s + 8*D,
    ((Side.debit_measurable hs _).const_mul _).add_const _,
    fun s => add_nonneg (mul_nonneg (by norm_num) (Side.debit_nonneg hs hf he _ _))
      (by positivity),fun q s _ => Edge.flow_upper hs hf he hpair hn₂ hv q s,?_⟩
  intro p hp t A h
  have hu := debit_price hν ha hn₂ hv hp h hC (hc _ ⟨hv.1,hq.trans (min_le_left ..)⟩ t)
  have hj := (hu.mul (by norm_num : (0:ℝ) ≤ 16)).add (Estimate.constant ha t (8*D))
  refine hj.relax ?_
  have hl := one_le_rpow hn' (by norm_num : (0:ℝ) ≤ 1/4)
  have hm := le_mul_of_one_le_right (by positivity : 0 ≤ 8*D)
    (one_le_mul_of_one_le_of_one_le hl h.one)
  linarith only [hm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Retained.Upper
end
