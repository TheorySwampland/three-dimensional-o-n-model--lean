module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Unit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Row
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Growth

/-! Comparison of the critical probe unit at a general integer length
to the unit of the heated law at the adjacent lower dyadic length.
The susceptibility only needs to decrease under heating. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat

open Critical Filter MeasureTheory NonGaussian StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Critical.Drop (axial)
open scoped Topology

open Decay.Flat (mesh meshRadius_mesh mesh_le_one)
open Length (Band input)
open NonGaussian.Threshold (boxDensity boxSum_mono boxSum_pos)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {p : RealTest} {T : ℕ → ℝ} {q : ℝ} {u : ℕ → ℕ} {Q P : FieldLaw 2}


def magnification (n : ℕ) : ℝ := (n : ℝ) / 2 ^ Nat.log 2 n

def dyadicWeight (b : Band) (n : ℕ) : ℝ :=
  (varianceUnit _ (input b).positive.twoPoint_nonneg (mesh (Nat.log 2 n))).val ^ 2

theorem dyadicWeight_pos (b : Band) (n : ℕ) : 0 < dyadicWeight b n :=
  sq_pos_of_pos (varianceUnit _ (input b).positive.twoPoint_nonneg _).property

theorem magnification_mem {n : ℕ} (hn : 0 < n) : magnification n ∈ Set.Icc 1 2 := by
  have hu := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
  rw [pow_succ'] at hu
  rw [magnification, Set.mem_Icc, le_div_iff₀ (by positivity),
    div_le_iff₀ (by positivity), one_mul]
  exact ⟨by exact_mod_cast Nat.pow_log_le_self 2 hn.ne', by exact_mod_cast hu.le⟩

theorem tendsto_log_two : Tendsto (Nat.log 2) atTop atTop := by
  refine tendsto_atTop.mpr fun j => ?_
  filter_upwards [eventually_ge_atTop (2 ^ j)] with n hn
  exact Nat.le_log_of_pow_le (by decide) hn

theorem dyadic_density (hν : IsFreeBoundaryState betaChi ν) (b : Band)
    {n : ℕ} (hn : 0 < n) :
    boxDensity (XY.freeState b) (2 ^ Nat.log 2 n) ≤ 8 * boxDensity ν n := by
  let d := 2 ^ Nat.log 2 n
  have hd : 0 < (d : ℝ) := Nat.cast_pos.mpr (by unfold d; positivity)
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hX : boxSum (XY.freeState b) d ≤ boxSum ν n := by
    refine le_trans ?_ (boxSum_mono hν (Nat.pow_log_le_self 2 hn.ne'))
    rw [free_unique hν NonGaussian.Threshold.free_at_chi]
    exact Finset.sum_le_sum fun _ _ =>
      StatisticalMechanics.PhaseDiagram.Threshold.free_twoPoint_mono
        (Length.in_band b.property).1.le b.property.2 _
  have hnd : (n : ℝ) ≤ 2 * d := by
    have hu := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
    rw [pow_succ'] at hu
    exact_mod_cast hu.le
  change _ / (d : ℝ)^3 ≤ 8 * (_ / (n : ℝ)^3)
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  refine (mul_le_mul hX (pow_le_pow_left₀ hn'.le hnd 3) (by positivity)
    (boxSum_pos hν _).le).trans_eq ?_
  ring

theorem dyadic_compare (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hu : ∀ i, 0 < u i) (ht : Tendsto u atTop atTop) :
    ∃ C : ℝ, ∀ᶠ i in atTop, ∀ b : Band,
      (probeUnit ν S p (reciprocal (u i) (hu i))).val ^ 2 / dyadicWeight b (u i) ∈
        Set.Icc 0 C := by
  obtain ⟨_, B, _, _, hB⟩ := Equator.Rigid.calibration hν hS hp
  refine ⟨8 * B, ?_⟩
  filter_upwards [hB u hu ht] with i hi b
  have hw := dyadicWeight_pos b (u i)
  have hd := one_le_box_density (input b) (mesh_le_one (Nat.log 2 (u i)))
  rw [meshRadius_mesh] at hd
  have hz := sq_nonneg (probeUnit ν S p (reciprocal (u i) (hu i))).val
  refine ⟨div_nonneg hz hw.le, (div_le_iff₀ hw).mpr ?_⟩
  refine (le_mul_of_one_le_right hz hd).trans ?_
  rw [mul_left_comm, mul_comm (8 * B)]
  refine mul_le_mul_of_nonneg_left ?_ hw.le
  refine (mul_le_mul_of_nonneg_left (dyadic_density hν b (hu i)) hz).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left hi.2 (by norm_num)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat
end
