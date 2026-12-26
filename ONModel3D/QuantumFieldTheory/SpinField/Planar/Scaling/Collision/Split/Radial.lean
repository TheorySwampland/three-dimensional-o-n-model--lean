module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Split.Radial.Bump
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Word.Motion

/-! Once the repeated-window readings have a limit at each separated
pair, compare those limits using shrinking probability bumps. A single
coefficient per charge then suffices on the entire separated locus. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Split

open Critical Critical.Interaction NonGaussian.Harmonic Filter MeasureTheory QFTInfra.Foundation
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (rotationPointEquiv rotationRealTestCLM IsUnitBumpAt shiftProbe)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ : ℝ}
  {k : ℕ} {x y : Point 2} {c d : ℝ}

private theorem rigid (h : Input ν S z μ Δ) {Q : Matrix (Fin 3) (Fin 3) ℝ}
    (hQ : Q.transpose * Q = 1) (hc : RepeatLimit μ k x y c)
    (hd : RepeatLimit μ k (Q.mulVec (x - y)) 0 d) : c = d := by
  let move (f : RealTest) := shiftProbe y (rotationRealTestCLM Q hQ f)
  let C := ‖(rotationPointEquiv Q hQ).symm.toContinuousLinearMap‖
  have hr : Tendsto (fun j => C * Rotation.radius j) atTop (𝓝 0) := by
    simpa only [mul_zero] using Rotation.radius_tendsto.const_mul C
  have hf (w : Point 2) (j : ℕ) :
      IsUnitBumpAt (move (bump (Q.mulVec (w - y)) j)) w (C * Rotation.radius j) := by
    simpa only [sub_add_cancel] using (Magnetic.rotated hQ (bump_at (Q.mulVec (w - y)) j)).shift y
  have hg (j) : IsUnitBumpAt (move (bump 0 j)) y (C * Rotation.radius j) := by
    simpa only [sub_self, Matrix.mulVec_zero] using hf y j
  refine tendsto_nhds_unique_of_eventuallyEq
    (hc _ _ (concentrates_of_bumps hr (hf x)) (concentrates_of_bumps hr hg))
    (hd _ _ (bump_concentrates _) (bump_concentrates _)) ?_
  refine Eventually.of_forall fun j => ?_
  simpa only [List.map_replicate, repeated, move] using congrArg Complex.re (h.moment_motion hQ y
    (List.replicate k (bump (Q.mulVec (x-y)) j)) (List.replicate k (bump 0 j)))

/-- The k positive and k negative insertions account for k copies of
the same unit-covariance scale factor. -/
theorem repeated_density (h : Input ν S z μ Δ) (r : Spacing) (k : ℕ) (f g : RealTest) :
    repeated μ k (Radial.density r f) (Radial.density r g) =
      (r.val ^ (2 * Δ)) ^ k * repeated μ k f g := by
  have hm := h.moment_density r (List.replicate k f) (List.replicate k g)
  have hp : (r.val ^ Δ) ^ (k+k) = (r.val ^ (2 * Δ)) ^ k := by
    rw [two_mul Δ, Real.rpow_add r.property, mul_pow, pow_add]
  simp only [List.map_replicate, List.length_replicate, ← Complex.ofReal_pow, hp] at hm
  rw [repeated, hm, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rfl

private theorem homogeneous (h : Input ν S z μ Δ) (r : Spacing)
    (hc : RepeatLimit μ k x 0 c) (hd : RepeatLimit μ k (r.val • x) 0 d) :
    d = c * (r.val ^ (-2 * Δ)) ^ k := by
  have hr : Tendsto (fun j => r.val⁻¹ * Rotation.radius j) atTop (𝓝 0) := by
    simpa only [mul_zero] using Rotation.radius_tendsto.const_mul r.val⁻¹
  have hf (j) : IsUnitBumpAt (Radial.density r (bump (r.val • x) j)) x
      (r.val⁻¹ * Rotation.radius j) := Radial.density_bump r (bump_at _ j)
  have hg (j) : IsUnitBumpAt (Radial.density r (bump 0 j)) 0 (r.val⁻¹ * Rotation.radius j) :=
    Radial.density_bump r (by rw [smul_zero]; exact bump_at _ _)
  have ht := (hd _ _ (bump_concentrates _) (bump_concentrates _)).const_mul ((r.val ^ (2*Δ)) ^ k)
  have he : c = (r.val ^ (2*Δ)) ^ k * d := tendsto_nhds_unique_of_eventuallyEq
    (hc _ _ (concentrates_of_bumps hr hf) (concentrates_of_bumps hr hg)) ht
    (Eventually.of_forall fun _ => repeated_density h r k _ _)
  rw [he, neg_mul, Real.rpow_neg r.property.le, inv_pow, mul_comm _ d, mul_assoc,
    mul_inv_cancel₀ (pow_ne_zero _ (Real.rpow_pos_of_pos r.property _).ne'), mul_one]

/-- The choice of coefficient is made at unit distance. It works for
both centers, every direction, and all concentrating probability tests. -/
theorem radial (h : Input ν S z μ Δ) (hu : Unique μ) :
    ∃ b : ℕ → ℝ, ∀ k : ℕ, ∀ x y : Point 2, x ≠ y →
      RepeatLimit μ k x y (b k * powerKernel Δ x y ^ k) := by
  have hn : Pair.axisPoint 1 ≠ 0 := by
    intro he
    simpa [Pair.axisPoint] using congrFun he 0
  choose b hb using fun k => hu k _ _ hn
  refine ⟨b, fun k x y hxy => ?_⟩
  obtain ⟨Q,hQ,ha⟩ := Magnetic.axis (x - y)
  let r : Spacing := ⟨radius (x - y), radius_pos (sub_ne_zero.mpr hxy)⟩
  have he : Q.mulVec (x-y) = r.val • Pair.axisPoint 1 := by
    rw [ha, ← radius_eq_length]
    funext i
    by_cases hi : i = 0 <;> simp [r, Pair.axisPoint, hi]
  obtain ⟨c,hc⟩ := hu k x y hxy
  obtain ⟨d,hd⟩ := hu k _ _ (smul_ne_zero r.property.ne' hn)
  have hid : c = b k * powerKernel Δ x y ^ k :=
    (rigid h hQ hc (by rw [he]; exact hd)).trans (homogeneous h r (hb k) hd)
  exact hid ▸ hc

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Split
