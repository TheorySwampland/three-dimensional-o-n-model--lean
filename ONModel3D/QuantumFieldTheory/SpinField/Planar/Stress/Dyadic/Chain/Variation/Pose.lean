module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Chain.Variation.Generator
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Window.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Dilate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Cube
public import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# The six one-parameter rigid motions

The angular convention rotates the first coordinate towards the second
one in the oriented plane orthogonal to the prescribed axis.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain

open QFTInfra.Foundation Matrix

open MeasureTheory
namespace Variation


open StatisticalMechanics.PhaseDiagram (SpinGroup)
open Rotation (plane turn_plane turn_plane_first turn_plane_second)
open Response.Root (dilate)
open scoped ContDiff

theorem separate (i : Fin 3) : i + 1 ≠ i + 2 := by fin_cases i <;> decide

def spin (a : Label) (t : ℝ) : SpinGroup 3 :=
  if a.1 = 0 then 1 else plane (separate a.2) t

def pose (d : ℝ) (a : Label) (t : ℝ) (x : Point 2) : Point 2 :=
  Grid.turn (spin a t) x + (d * t) • (probe a).1

theorem turn_identity (x : Point 2) : Grid.turn 1 x = x := rfl

private theorem by_turn {g h : SpinGroup 3} (ht : ∀ x, Grid.turn g x = Grid.turn h x) : g = h := by
  apply Subtype.ext
  ext x i
  exact congrFun (ht (WithLp.ofLp x)) i

private theorem turn_plane_other {i j k : Fin 3} (h : i ≠ j) (hi : k ≠ i) (hj : k ≠ j)
    (t : ℝ) (x : Point 2) : Grid.turn (plane h t) x k = x k := by
  rw [turn_plane]
  change Critical.planeTurn (N := 3) i j t (WithLp.toLp 2 x) k = _
  change (if k = i then Real.cos t * x i + Real.sin t * x j
    else if k = j then Real.cos t * x j - Real.sin t * x i else x k) = x k
  rw [ite_eq_right hi, ite_eq_right hj]

private theorem plane_zero {i j : Fin 3} (h : i ≠ j) : plane h 0 = 1 := by
  apply by_turn
  intro x
  rw [turn_identity]
  ext k
  by_cases hi : k = i
  · subst k
    simp [turn_plane_first]
  by_cases hj : k = j
  · subst k
    simp [turn_plane_second]
  exact turn_plane_other h hi hj 0 x

private theorem plane_add {i j : Fin 3} (h : i ≠ j) (u t : ℝ) :
    plane h (u + t) = plane h u * plane h t := by
  apply by_turn
  intro x
  rw [Grid.turn_mul]
  ext k
  by_cases hi : k = i
  · subst k
    rw [turn_plane_first, turn_plane_first, turn_plane_first, turn_plane_second,
      Real.cos_add, Real.sin_add]
    ring

  by_cases hj : k = j
  · subst k
    rw [turn_plane_second, turn_plane_second, turn_plane_first, turn_plane_second,
      Real.cos_add, Real.sin_add]
    ring
  rw [turn_plane_other h hi hj, turn_plane_other h hi hj, turn_plane_other h hi hj]

theorem spin_zero (a : Label) : spin a 0 = 1 := by simp [spin, plane_zero]

theorem spin_add (a : Label) (u t : ℝ) : spin a (u + t) = spin a u * spin a t := by
  by_cases h : a.1 = 0
  · simp [spin, h]
  simp [spin, h, plane_add]

theorem spin_neg (a : Label) (t : ℝ) : spin a (-t) = (spin a t)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← spin_add, neg_add_cancel, spin_zero]

theorem pose_zero (d : ℝ) (a : Label) (x : Point 2) : pose d a 0 x = x := by
  simp [pose, spin_zero, turn_identity]

theorem pose_add (d : ℝ) (a : Label) (u t : ℝ) (x : Point 2) :
    pose d a (u + t) x = pose d a u (pose d a t x) := by
  by_cases h : a.1 = 0
  · simp only [pose, spin, h, ↓reduceIte, turn_identity, mul_add, add_smul]
    abel
  simp [pose, probe, h, spin_add, Grid.turn_mul]

private theorem smooth_plane {i j : Fin 3} (h : i ≠ j) :
    ContDiff ℝ ∞ (fun p : ℝ × Point 2 => Grid.turn (plane h p.1) p.2) := by
  apply contDiff_pi.mpr
  intro k
  by_cases hi : k = i
  · subst k
    simp only [turn_plane_first]
    fun_prop
  by_cases hj : k = j
  · subst k
    simp only [turn_plane_second]
    fun_prop
  simp only [turn_plane_other h hi hj]
  fun_prop

theorem smooth_pose (d : ℝ) (a : Label) :
    ContDiff ℝ ∞ (fun p : ℝ × Point 2 => pose d a p.1 p.2) := by
  unfold pose
  apply ContDiff.add
  · by_cases h : a.1 = 0
    · simp only [spin, h, ↓reduceIte, turn_identity]
      exact contDiff_snd
    simp only [spin, h, ↓reduceIte]
    exact smooth_plane _
  fun_prop

private theorem axis_cross (x : Point 2) (i k : Fin 3) :
    (x ⨯₃ Pi.single i 1) k =
      if k = i + 1 then x (i + 2) else if k = i + 2 then -x (i + 1) else 0 := by
  fin_cases i <;> fin_cases k <;> norm_num [cross_apply, Pi.single_apply]

private theorem angle_zero (i : Fin 3) (x : Point 2) :
    HasDerivAt (fun t => Grid.turn (plane (separate i) t) x) (x ⨯₃ Pi.single i 1) 0 := by
  apply hasDerivAt_pi.mpr
  intro k
  rw [axis_cross]
  by_cases hi : k = i + 1
  · subst k
    simp only [turn_plane_first, ↓reduceIte]
    simpa using ((Real.hasDerivAt_cos 0).mul_const (x (i + 1))).fun_add
      ((Real.hasDerivAt_sin 0).mul_const (x (i + 2)))
  by_cases hj : k = i + 2
  · subst k
    simp only [turn_plane_second, hi, ↓reduceIte]
    simpa using ((Real.hasDerivAt_cos 0).mul_const (x (i + 2))).fun_sub
      ((Real.hasDerivAt_sin 0).mul_const (x (i + 1)))
  simp only [turn_plane_other (separate i) hi hj, hi, hj, ↓reduceIte]
  exact hasDerivAt_const 0 _

theorem pose_derivative (d : ℝ) (a : Label) (x : Point 2) :
    HasDerivAt (fun t => pose d a t x) (velocity (dilate d (probe a)) x) 0 := by
  by_cases h : a.1 = 0
  · simp only [pose, spin, h, ↓reduceIte, turn_identity, velocity, dilate, probe,
      map_zero, add_zero]
    simpa using! (((hasDerivAt_id' (0 : ℝ)).const_mul d).smul_const
      (Pi.single a.2 (1 : ℝ))).const_add x
  simp only [pose, spin, h, ↓reduceIte, velocity, dilate, probe, smul_zero,
    add_zero, zero_add]
  exact angle_zero a.2 x

theorem backward_derivative (k d : ℝ) (a : Label) (x : Point 2) :
    HasDerivAt (fun t => pose (k*d) a (-t) x) (speed k 0 (dilate d (probe a)) x) 0 := by
  have hd := (pose_derivative (k * d) a x).scomp_of_eq 0
    (hasDerivAt_id' (0 : ℝ)).neg (neg_zero.symm)
  simp only [neg_smul, one_smul] at hd
  simp only [speed_eq, velocity, dilate, map_zero, LinearMap.zero_apply, add_zero, smul_smul]
  exact hd

theorem pose_pull (k d : ℝ) (a : Label) (t : ℝ) (g : SpinGroup 3) (q x : Point 2) :
    Grid.turn (spin a t * g)⁻¹ (q - k • pose d a t x) =
      Grid.turn g⁻¹ (pose (k*d) a (-t) q - k • x) := by
  rw [_root_.mul_inv_rev, Grid.turn_mul]
  congr 1
  by_cases h : a.1 = 0
  · simp only [pose, spin, h, ↓reduceIte, inv_one, turn_identity, smul_add,
      smul_smul, mul_neg, neg_smul, mul_assoc]
    abel
  simp only [pose, probe, h, ↓reduceIte, smul_zero, add_zero, spin_neg,
    Grid.turn_sub, Grid.turn_smul, Grid.turn_inv]

theorem pose_scale (d : ℝ) (a : Label) (t : ℝ) (x : Point 2) :
    pose d a t (d • x) = d • pose 1 a t x := by
  rw [pose, pose, Grid.turn_smul, smul_add, smul_smul, one_mul]

theorem pose_bound (a : Label) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (x : Point 2) :
    ‖pose 1 a t x‖ ≤ 2 * ‖x‖ + 1 := by
  refine (norm_add_le _ _).trans (add_le_add (Grid.turn_le _ _) ?_)
  rw [norm_smul, one_mul, Real.norm_of_nonneg ht.1]
  exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans (probe_bound a).1

end Variation

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain
end
