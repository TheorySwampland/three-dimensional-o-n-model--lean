module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Spot.List.Limit
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Word.Motion
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Higher.Pair
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Magnetic.Rotation

/-! Transport the probability bumps for a fixed separated list. The
original and transformed readings are limits of the same field moments,
up to the common dilation factor for each magnetic insertion. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Spot

open Critical Filter NonGaussian.Harmonic QFTInfra.Foundation
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (rotationPointEquiv rotationRealTestCLM IsUnitBumpAt shiftProbe)
open Split (bump bump_at concentrates_of_bumps)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ : ℝ}
  {P N : List (Point 2)} {Q : Matrix (Fin 3) (Fin 3) ℝ}

private theorem pullback (h : Input ν S z μ Δ) (hi : (P ++ N).Nodup)
    (f : Point 2 → Point 2) (hf : Function.Injective f) (T : RealTest → RealTest)
    (hT : ∀ x, Concentrates (fun j => T (bump (f x) j)) x) (c : ℝ)
    (hm : ∀ A B : List RealTest, moment μ (A.map T) (B.map T) =
      (c : ℂ) ^ (A.length + B.length) * moment μ A B) :
    list ν z P N = c ^ (P.length + N.length) * list ν z (P.map f) (N.map f) := by
  have hi' : (P.map f ++ N.map f).Nodup := by rw [← List.map_append]; exact hi.map hf
  have ht := tendsto_list h hi (f := fun j x => T (bump (f x) j)) hT
  have ht' := (tendsto_list_bump h hi').const_mul ((c : ℂ) ^ (P.length + N.length))
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul, Complex.ofReal_pow]
  refine tendsto_nhds_unique_of_eventuallyEq ht ht' (Eventually.of_forall fun j => ?_)
  simpa only [List.map_map, List.length_map, Function.comp_def] using
    hm ((P.map f).map fun u => bump u j) ((N.map f).map fun u => bump u j)

theorem list_rigid (h : Input ν S z μ Δ) (hQ : Q.transpose * Q = 1)
    (a : Point 2) (hi : (P ++ N).Nodup) :
    list ν z (P.map fun x => Q.mulVec (x - a)) (N.map fun x => Q.mulVec (x - a)) =
      list ν z P N := by
  let T (p : RealTest) := shiftProbe a (rotationRealTestCLM Q hQ p)
  let C := ‖(rotationPointEquiv Q hQ).symm.toContinuousLinearMap‖
  have hf : Function.Injective (fun x => Q.mulVec (x - a)) :=
    (rotationPointEquiv Q hQ).injective.comp sub_left_injective
  have hr : Tendsto (fun j => C * Rotation.radius j) atTop (𝓝 0) := by
    simpa only [mul_zero] using Rotation.radius_tendsto.const_mul C
  have hT (x : Point 2) (j : ℕ) :
      IsUnitBumpAt (T (bump (Q.mulVec (x - a)) j)) x (C * Rotation.radius j) := by
    simpa only [T, C, sub_add_cancel] using
      (Magnetic.rotated hQ (bump_at (Q.mulVec (x - a)) j)).shift a
  have he := pullback h hi _ hf T (fun x => concentrates_of_bumps hr (hT x)) 1
    (fun A B => by simpa only [Complex.ofReal_one, one_pow, one_mul, T] using
      h.moment_motion hQ a A B)
  simpa only [one_pow, one_mul] using he.symm

theorem list_translate (h : Input ν S z μ Δ) (a : Point 2) (hi : (P ++ N).Nodup) :
    list ν z (P.map fun x => x + a) (N.map fun x => x + a) = list ν z P N := by
  simpa only [sub_neg_eq_add, Matrix.one_mulVec] using
    list_rigid h (Q := 1) (by simp) (-a) hi

theorem list_rotate (h : Input ν S z μ Δ) (hQ : Q.transpose * Q = 1) (hi : (P ++ N).Nodup) :
    list ν z (P.map Q.mulVec) (N.map Q.mulVec) = list ν z P N := by
  simpa only [sub_zero] using list_rigid h hQ 0 hi

theorem list_motion (h : Input ν S z μ Δ) (hQ : Q.transpose * Q = 1)
    (a : Point 2) (hi : (P ++ N).Nodup) :
    list ν z (P.map fun x => Q.mulVec x + a) (N.map fun x => Q.mulVec x + a) =
      list ν z P N := by
  have hi' : (P.map Q.mulVec ++ N.map Q.mulVec).Nodup := by
    rw [← List.map_append]
    exact hi.map (rotationPointEquiv Q hQ).injective
  simpa only [List.map_map, Function.comp_def] using
    (list_translate h a hi').trans (list_rotate h hQ hi)

theorem list_scale (h : Input ν S z μ Δ) (r : Spacing) (hi : (P ++ N).Nodup) :
    list ν z (P.map fun x => r.val • x) (N.map fun x => r.val • x) =
      (r.val ^ (-Δ)) ^ (P.length + N.length) * list ν z P N := by
  have hr : Tendsto (fun j => r.val⁻¹ * Rotation.radius j) atTop (𝓝 0) := by
    simpa only [mul_zero] using Rotation.radius_tendsto.const_mul r.val⁻¹
  have he := pullback h hi _ (smul_right_injective (Point 2) r.property.ne')
    (Radial.density r) (fun x => concentrates_of_bumps hr (fun j =>
      Radial.density_bump r (bump_at (r.val • x) j))) (r.val ^ Δ) (h.moment_density r)
  rw [he, Real.rpow_neg r.property.le, inv_pow, ← mul_assoc,
    inv_mul_cancel₀ (pow_ne_zero _ (Real.rpow_pos_of_pos r.property _).ne'), one_mul]

theorem list_pair (h : Input ν S z μ Δ) (hu : UnitCovariance μ Δ)
    {x y : Point 2} (hxy : x ≠ y) : list ν z [x] [y] = powerKernel Δ x y := by
  have hi : ([x] ++ [y]).Nodup := by simp [hxy]
  exact Complex.ofReal_injective (tendsto_nhds_unique (tendsto_list_bump h hi)
    (pair_tendsto_of_concentrates hu hxy (Split.bump_concentrates x) (Split.bump_concentrates y)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Spot
