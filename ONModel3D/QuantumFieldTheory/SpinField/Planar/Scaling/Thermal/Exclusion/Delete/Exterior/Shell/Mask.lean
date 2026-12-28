module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Packing.Gap
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Tactic.NormNum

/-! Fix smooth radial cutoffs for the shell and each stress point.
Scale the same small cutoff by the capped nearest distance. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Shell

open Packing (radius radius_le radius_pos Admits gap_le_one)
open Filter
open scoped Classical Topology ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {S : Finset E} {x y z : E}

def fraction : ℝ := 1 / 16

theorem fraction_pos : 0 < fraction := by norm_num [fraction]

theorem fraction_le : fraction ≤ 1 := by norm_num [fraction]

def inner (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] : ContDiffBump (0 : E) :=
  ⟨60,70,by norm_num,by norm_num⟩

def outer (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] : ContDiffBump (0 : E) :=
  ⟨fraction,1/8,fraction_pos,by norm_num [fraction]⟩

def base (y : E) : ℝ := 1 - inner E y

def mask (S : Finset E) (x y : E) : ℝ :=
  outer E ((radius S x)⁻¹ • (y-x))

def correction (S : Finset E) (x y : E) : ℝ := mask S x y * (base x - base y)

def cutoff (S : Finset E) (y : E) : ℝ := base y + ∑ x ∈ S, correction S x y

theorem base_smooth : ContDiff ℝ ∞ (base : E → ℝ) :=
  contDiff_const.sub (inner E).contDiff

theorem mask_smooth (S : Finset E) (x : E) : ContDiff ℝ ∞ (mask S x) :=
  (outer E).contDiff.comp ((contDiff_id.sub contDiff_const).const_smul _)

theorem cutoff_smooth (S : Finset E) : ContDiff ℝ ∞ (cutoff S) :=
  base_smooth.add (ContDiff.sum fun x _ => (mask_smooth S x).mul
    (contDiff_const.sub base_smooth))

omit [FiniteDimensional ℝ E] in
theorem mask_norm (S : Finset E) (x y : E) :
    ‖(radius S x)⁻¹ • (y-x)‖ = dist y x / radius S x := by
  rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (radius_pos S x).le),
    inv_mul_eq_div,dist_eq_norm]

theorem mask_near (h : dist y x ≤ fraction * radius S x) : mask S x y = 1 := by
  apply (outer E).one_of_mem_closedBall
  rw [Metric.mem_closedBall,dist_zero_right,mask_norm]
  exact (div_le_iff₀ (radius_pos S x)).mpr h

theorem mask_far (h : (1/8:ℝ) * radius S x ≤ dist y x) : mask S x y = 0 := by
  apply (outer E).zero_of_le_dist
  rw [dist_zero_right,mask_norm]
  exact (le_div_iff₀ (radius_pos S x)).mpr h

theorem mask_le (S : Finset E) (x y : E) : |mask S x y| ≤ 1 := by
  unfold mask
  rw [abs_of_nonneg (outer E).nonneg]
  exact (outer E).le_one

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Shell
