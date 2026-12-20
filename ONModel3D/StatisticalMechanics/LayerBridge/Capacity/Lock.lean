module

public import ONModel3D.StatisticalMechanics.LayerBridge.Capacity.Model
public import ONModel3D.StatisticalMechanics.FixedCenter.Concentration
import ONModel3D.StatisticalMechanics.BondTransform
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic.Ring

/-! Concentration of one spin under a large positive field, with a
bounded oscillation of its remaining energy. See ising-ii/center.md,
lines 37–44 and os/vector/fixed.md, lines 89–92. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Capacity

open Filter MeasureTheory
open PhaseDiagram.Length (pole norm_pole pole_apply inner_pole)
open scoped Topology

variable {N : ℕ+}

def targetSpin (j : Fin N) : Spin N :=
  ⟨pole j, mem_sphere_zero_iff_norm.mpr (norm_pole j)⟩

theorem targetSpin_apply (j : Fin N) : (targetSpin j).val j = 1 := by
  simp [targetSpin, pole_apply]

def deviation (j : Fin N) (z : Spin N) : ℝ := ‖z.val - pole j‖

theorem continuous_deviation (j : Fin N) : Continuous (deviation j) :=
  (continuous_subtypeVal.sub continuous_const).norm

theorem deviation_nonneg (j : Fin N) (z : Spin N) : 0 ≤ deviation j z := norm_nonneg _

theorem deviation_le (j : Fin N) (z : Spin N) : deviation j z ≤ 2 := by
  refine (norm_sub_le _ _).trans ?_
  rw [norm_eq_of_mem_sphere, norm_pole, one_add_one_eq_two]

def lock (j : Fin N) (M : ℝ) : ℝ :=
  (∫ z : Spin N, deviation j z * Real.exp (M * z.val j) ∂sphereLaw N) /
    (∫ z : Spin N, Real.exp (M * z.val j) ∂sphereLaw N)

theorem lock_nonneg (j : Fin N) (M : ℝ) : 0 ≤ lock j M :=
  div_nonneg (integral_nonneg fun z => mul_nonneg (deviation_nonneg j z) (Real.exp_pos _).le)
    (integral_nonneg fun _ => (Real.exp_pos _).le)

private theorem continuous_coord (j : Fin N) : Continuous (fun z : Spin N => z.val j) :=
  (EuclideanSpace.proj j).continuous.comp continuous_subtypeVal

theorem tendsto_lock (j : Fin N) : Tendsto (lock j) atTop (𝓝 0) := by
  have hm (z : Spin N) : z.val j ≤ (targetSpin j).val j := by
    rw [targetSpin_apply]
    refine (le_abs_self _).trans ?_
    rw [← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le z.val j).trans_eq (norm_eq_of_mem_sphere z)
  have hz (z : Spin N) (h : z.val j = (targetSpin j).val j) : deviation j z = 0 := by
    apply sq_eq_zero_iff.mp
    rw [deviation, norm_sub_rev, norm_sub_sq_real, norm_pole, inner_pole,
      norm_eq_of_mem_sphere, h, targetSpin_apply]
    norm_num
  have ht := FixedCenter.tendsto_tilted_of_max (sphereLaw N) (continuous_coord j)
    (continuous_deviation j) hm hz
  refine ht.congr' (Eventually.of_forall fun M => ?_)
  simp only [integral_tilted, smul_eq_mul, ← mul_div_assoc, integral_div,
    mul_comm _ (deviation j _), lock]

theorem lock_le (j : Fin N) (M C : ℝ) {R : Spin N → ℝ} (hr : Continuous R)
    (hb : ∀ x y, |R x - R y| ≤ C) :
    (∫ z, deviation j z * Real.exp (M * z.val j + R z) ∂sphereLaw N) ≤
      Real.exp C * lock j M * ∫ z, Real.exp (M * z.val j + R z) ∂sphereLaw N := by
  let w (z : Spin N) := Real.exp (M * z.val j)
  let u (z : Spin N) := Real.exp (M * z.val j + R z)
  have hw : Continuous w := ((continuous_coord j).const_mul M).rexp
  have hu : Continuous u := (((continuous_coord j).const_mul M).add hr).rexp
  have iw : Integrable w (sphereLaw N) := hw.integrable_of_hasCompactSupport (.of_compactSpace _)
  have iu : Integrable u (sphereLaw N) := hu.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hp : 0 < ∫ z, w z ∂sphereLaw N := integral_exp_pos iw
  let D := (Real.exp C * ∫ z, u z ∂sphereLaw N) / ∫ z, w z ∂sphereLaw N
  have hD (x : Spin N) : Real.exp (R x) ≤ D := by
    apply (le_div_iff₀ hp).mpr
    rw [← integral_const_mul, ← integral_const_mul]
    refine integral_mono (iw.const_mul _) (iu.const_mul _) fun y => ?_
    dsimp only [w, u]
    rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    linarith only [le_of_abs_le (hb x y)]
  calc
    _ ≤ ∫ z, deviation j z * w z * D ∂sphereLaw N := by
      refine integral_mono (((continuous_deviation j).mul hu).integrable_of_hasCompactSupport
        (.of_compactSpace _)) ((((continuous_deviation j).mul hw).integrable_of_hasCompactSupport
          (.of_compactSpace _)).mul_const D) fun z => ?_
      dsimp only [w, u]
      rw [Real.exp_add, ← mul_assoc]
      exact mul_le_mul_of_nonneg_left (hD z)
        (mul_nonneg (deviation_nonneg j z) (Real.exp_pos _).le)
    _ = _ := by
      rw [integral_mul_const]
      unfold D w u lock
      ring

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Capacity
end
end
