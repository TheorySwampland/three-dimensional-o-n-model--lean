module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Inversion.Tensor
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-! At time zero inversion preserves the normal tensor component.
The inverted point approaches the plane through positive heights. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Inversion

open Critical MeasureTheory Filter NonGaussian Metric Set QFTInfra.Foundation
open QFTInfra.OsterwalderSchraderAxiom renaming timeReflection → reverseTime
open Axis.Purity.Insert (Grid Column)
open Selection.Network.Mobius (Table)
open Selection.Network.Eliminate.Origin.Cap.Traction
open Element (boxOf Admissible compact_boxOf)
open Planar.Stress.WardFlux (entry)
open FirstZero.Ball (integrate)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {hν : IsFreeBoundaryState betaChi ν}
    {U : Ultrafilter ℕ} {t : ℕ → ℝ} {g : Grid hν U t} (X : Column g)
    {n : ℕ} {f : Fin n → RealTest} {w : Point 2}


open QFTInfra.CFT
open Planar.Stress.Geometry (continuous_radius radius_pos)
open Element (planePoint clockPoint)
open Matrix

def ratio (a : ℝ) (z : ℂ) := (radius (position a z) ^ 2)⁻¹

theorem ratio_pos {a : ℝ} (ha : 0 < a) (z : ℂ) : 0 < ratio a z :=
  inv_pos.mpr (pow_pos (radius_pos (nonzero (by rwa [position_zero]))) 2)

theorem center (a : ℝ) (z : ℂ) :
    inversion (position a z) = position (ratio a z * a) (ratio a z • z) := by
  change ratio a z • (clockPoint a + planePoint z) = _
  rw [smul_add,position,clockPoint,clockPoint,smul_smul]
  refine congrArg (clockPoint (ratio a z * a) + ·) ?_
  funext k
  fin_cases k <;> simp [planePoint]

theorem length (z : ℂ) : radius (position 0 z) = ‖z‖ := by
  rw [position,clockPoint,zero_smul,zero_add]
  have he : radius (planePoint z)^2 = ‖z‖^2 := by
    rw [radius,Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),Fin.sum_univ_three,
      Complex.sq_norm,Complex.normSq_apply]
    simp [planePoint,sq]
  exact (sq_eq_sq₀ (Real.sqrt_nonneg _) (norm_nonneg _)).mp he

theorem radius_limit (z : ℂ) :
    Tendsto (fun a => radius (position a z)) (𝓝[>] (0:ℝ)) (𝓝 ‖z‖) := by
  have h : Continuous (fun a => position a z) :=
    (continuous_id.smul continuous_const).add continuous_const
  rw [← length]
  exact ((continuous_radius.comp h).tendsto 0).mono_left nhdsWithin_le_nhds

theorem ratio_limit {z : ℂ} (hz : z ≠ 0) :
    Tendsto (fun a => ratio a z) (𝓝[>] (0:ℝ)) (𝓝 ((‖z‖^2)⁻¹)) :=
  ((radius_limit z).pow 2).inv₀ (pow_ne_zero _ (norm_ne_zero_iff.mpr hz))

theorem height_limit {z : ℂ} (hz : z ≠ 0) :
    Tendsto (fun a => ratio a z * a) (𝓝[>] (0:ℝ)) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · simpa only [id_eq,mul_zero] using (ratio_limit hz).mul
      (tendsto_id.mono_right (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)) (a := 0)))
  filter_upwards [self_mem_nhdsWithin] with a ha using mul_pos (ratio_pos ha z) ha

private theorem axis_limit {z : ℂ} (hz : z ≠ 0) (i : Fin 3) :
    Tendsto (fun a => reflection (position a z) i 0) (𝓝[>] (0:ℝ))
      (𝓝 ((1 : Planar.Stress.Tensor) i 0)) := by
  have hp : Continuous (fun a => position a z i) :=
    (continuous_apply i).comp ((continuous_id.smul continuous_const).add continuous_const :
      Continuous (fun a => position a z))
  have ht := (tendsto_const_nhds (x := (2:ℝ))).div ((radius_limit z).pow 2)
    (pow_ne_zero _ (norm_ne_zero_iff.mpr hz))
  have h₀ : Tendsto (fun a : ℝ => a) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have h := (tendsto_const_nhds (x := (1 : Planar.Stress.Tensor) i 0)).sub
    (ht.mul (((hp.tendsto 0).mono_left nhdsWithin_le_nhds).mul h₀))
  simpa only [reflection,Matrix.sub_apply,Matrix.smul_apply,Matrix.vecMulVec_apply,
    Pi.div_apply,smul_eq_mul,position_zero,mul_zero,sub_zero] using h

theorem rotated_apply (w : Point 2) (i j : Fin 3) :
    rotated w i j = reflection w i 0 * reflection w j 0 := by
  rw [rotated,Matrix.mul_apply,Finset.sum_eq_single_of_mem 0 (Finset.mem_univ _)]
  · rw [Matrix.mul_single_apply_same,mul_one,Matrix.transpose_apply]
  intro k _ hk
  rw [Matrix.mul_single_apply_of_ne _ _ _ _ _ hk,zero_mul]

theorem rotated_limit {z : ℂ} (hz : z ≠ 0) (i j : Fin 3) :
    Tendsto (fun a => rotated (position a z) i j) (𝓝[>] (0:ℝ))
      (𝓝 ((1 : Planar.Stress.Tensor) i 0 * (1 : Planar.Stress.Tensor) j 0)) := by
  simp only [rotated_apply]
  exact (axis_limit hz i).mul (axis_limit hz j)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Inversion
end
