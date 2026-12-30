module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Condition.Block.Energy
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Condition.Mesh.Unit
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! For gaps at least a fixed power of the magnetic length, every
fixed polynomial in the source strength is bounded by a power of
the gap measured in magnetic lengths. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition.Mesh

open Critical Filter MeasureTheory
open NonGaussian (betaChi)
open Stress.Fixed.Gap
open Block (energy)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {τ M Δ A U : ℝ}
    {z : Collision.UnitFn} {a : Spacing} {N : ℕ}

theorem budget (hν : IsFreeBoundaryState betaChi ν) (hΔ : 0 ≤ Δ) (hM : 1 ≤ M)
    (hA : 0 ≤ A) (hN : 1 ≤ N) (h : Report.unit ν N * dose z a ≤ U) :
    energy ν (A*M^(3-Δ)*dose z a) N ≤ 8 * (A*U)^2 * M^6 := by
  have hn : 1 ≤ (N:ℝ) := by exact_mod_cast hN
  have hv : ((N:ℝ)+1)^3 ≤ 8*(N:ℝ)^3 := by
    rw [show (8:ℝ) = 2^3 by norm_num,← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by linarith only [hn]) _
  have hx := NonGaussian.Threshold.boxSum_pos hν N
  have hd := dose_pos z a
  have hu := Report.unit_pos hν hN
  have hp : M^(3-Δ) ≤ M^3 := by
    have h := Real.rpow_le_rpow_of_exponent_le hM (show 3-Δ ≤ (3:ℕ) by push_cast; linarith)
    rwa [Real.rpow_natCast] at h
  calc
    _ ≤ 8*(N:ℝ)^3 * ((A*M^(3-Δ)*dose z a)^2 * NonGaussian.boxSum ν N) :=
      mul_le_mul_of_nonneg_right hv (by positivity)
    _ = 8 * (A*M^(3-Δ)*(Report.unit ν N*dose z a))^2 := by
      rw [mul_pow (A * _) (Report.unit ν N * dose z a),mul_pow (Report.unit _ _),
        Report.unit,Real.sq_sqrt (by positivity)]
      ring
    _ ≤ 8 * (A*M^3*U)^2 := by gcongr
    _ = _ := by ring

theorem threshold (hτ : τ < 1) (V κ : ℝ) (k : ℕ) :
    ∃ p : ℕ, ∀ Y : ℝ, ∀ᶠ M : ℝ in atTop, ∀ b : ℝ, M^(-τ) ≤ b →
      let L := M*b/32
      1 ≤ M ∧ 1 ≤ L ∧ Y ≤ L ∧ V*M^6 ≤ L^p ∧ 8*κ*M ≤ (L^(p+(k+1)+2))^2 ∧
        1/L^(k+1) ≤ 1/(M*b)^k := by
  obtain ⟨n,hn⟩ := exists_nat_ge (1/(1-τ))
  have hn' : 1 ≤ (1-τ)*n := (div_le_iff₀' (sub_pos.mpr hτ)).mp hn
  refine ⟨1+2*n*6,fun Y => ?_⟩
  let Z := max (max (max 32 Y) V) (max (8*κ) (32^k))
  filter_upwards [(tendsto_rpow_atTop (sub_pos.mpr hτ)).eventually_ge_atTop (32*Z),
    eventually_ge_atTop 1] with M hm hM b hb
  let L := M*b/32
  have hg : 32*L = M*b := by unfold L; ring
  have hh : M^(1-τ) ≤ 32*L := by
    rw [Real.rpow_sub (by positivity),Real.rpow_one,div_eq_mul_inv,hg]
    rw [Real.rpow_neg (by positivity)] at hb
    exact mul_le_mul_of_nonneg_left hb (by positivity)
  have hz : Z ≤ L := by linarith only [hm,hh]
  unfold Z at hz
  simp only [max_le_iff] at hz
  obtain ⟨⟨⟨hL,hY⟩,hV⟩,hκ,hk⟩ := hz
  have h₁ : 1 ≤ L := by linarith only [hL]
  have hu : M ≤ L^(2*n) := by
    calc
      M = M^(1:ℝ) := (Real.rpow_one _).symm
      _ ≤ M^((1-τ)*n) := Real.rpow_le_rpow_of_exponent_le hM hn'
      _ = (M^(1-τ))^n := Real.rpow_mul_natCast (by positivity) _ _
      _ ≤ (L^2)^n := pow_le_pow_left₀ (by positivity)
        (hh.trans (by rw [sq]; exact mul_le_mul_of_nonneg_right hL (by positivity))) _
      _ = _ := (pow_mul ..).symm
  refine ⟨hM,h₁,hY,?_,?_,?_⟩
  · rw [pow_add,pow_one,pow_mul L (2*n)]
    exact mul_le_mul hV (pow_le_pow_left₀ (by positivity) hu 6) (by positivity) (by positivity)
  · refine (mul_le_mul hκ hu (by positivity) (by positivity)).trans ?_
    rw [← pow_succ',← pow_mul]
    exact pow_le_pow_right₀ h₁ (by omega)
  have hb' : 0 < b := (Real.rpow_pos_of_pos (by positivity) _).trans_le hb
  change 1/L^(k+1) ≤ _
  rw [← hg,mul_pow,pow_succ' L k]
  exact div_le_div_of_nonneg_left zero_le_one (by positivity)
    (mul_le_mul_of_nonneg_right hk (by positivity))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition.Mesh
end
