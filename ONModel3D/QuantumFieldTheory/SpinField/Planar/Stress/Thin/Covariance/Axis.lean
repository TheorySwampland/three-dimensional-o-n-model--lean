module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Thin.Covariance.Radial

/-! # Pointwise reflection positivity for the radial representative

Translate the same cubic bump to each test point. Finite cardinality
allows a single scale at which all supports lie on the open side. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin.Covariance

open Critical Filter MeasureTheory QFTInfra.Foundation
open OrderedPhase OrderedPhase.Rotation
open scoped Topology

open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (FieldMirror CubicLabel coordinateFieldMirror shiftProbe shiftProbe_apply)

variable {N : ℕ+} {μ : FieldLaw N} {b : SpinSpace N} {G : Point 2 → ℝ}

private theorem flip_shift (z : Point 2) (r : ℝ) (hr : 0 < r) :
    (coordinateFieldMirror 0).reflectTest (shiftProbe z (cubicBump r hr)) =
      shiftProbe (planeFlip 0 z) (cubicBump r hr) := by
  have he (x : Point 2) : cubicBump r hr ((coordinateFieldMirror 0).reflect x) = cubicBump r hr x := by
    rw [← CubicLabel.coordinate_pointEquiv, cubicBump_invariant]
  apply SchwartzMap.ext
  intro x
  have hz : (coordinateFieldMirror 0).reflect (planeFlip 0 z) = z := (coordinateFieldMirror 0).reflect_involutive _
  have hs : (coordinateFieldMirror 0).reflect x - z = (coordinateFieldMirror 0).reflect (x - planeFlip 0 z) := by rw [map_sub, hz]
  rw [FieldMirror.reflectTest_apply,shiftProbe_apply,shiftProbe_apply,hs,he]

theorem shift_compact (z : Point 2) {f : RealTest} (hf : HasCompactSupport ⇑f) :
    HasCompactSupport ⇑(shiftProbe z f) :=
  hf.comp_homeomorph (Homeomorph.subRight z)

private theorem shift_positive (z : Point 2) {r : ℝ} (hr : 0 < r) (hz : r < z 0)
    (x : Point 2) (hx : x 0 ≤ 0) : shiftProbe z (cubicBump r hr) x = 0 := by
  rw [shiftProbe_apply]
  by_contra he
  have hs := Metric.mem_closedBall.mp ((isUnitBumpAt_cubicBump r hr).support he)
  rw [dist_zero_right] at hs
  have hl := (norm_le_pi_norm (x-z) 0).trans hs
  rw [Pi.sub_apply,Real.norm_eq_abs] at hl
  linarith [(abs_le.mp hl).1]

theorem Regular.axis (h : Regular μ b G) (hm : Wick.MomentData μ) :
    Axis (profile G) := by
  intro I _ u hu c
  have hn (i j : I) : u i - planeFlip 0 (u j) ≠ 0 := by
    intro he
    have ha := congrFun (sub_eq_zero.mp he) 0
    simp only [planeFlip_apply, ↓reduceIte] at ha
    linarith [hu i, hu j]
  simp only [h.on_ray]
  let F (n : ℕ) (i j : I) := c i * c j *
    smoothed (fieldPair μ b) (bumpScale n) (bumpScale_pos n) (u i - planeFlip 0 (u j))
  have ht : Tendsto (fun n => ∑ i, ∑ j, F n i j) atTop
      (𝓝 (∑ i, ∑ j, c i * c j * G (u i - planeFlip 0 (u j)))) :=
    tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
      (h.limit _ (hn i j)).const_mul _
  apply ge_of_tendsto ht
  filter_upwards [eventually_all.mpr (fun i => bumpScale_limit.eventually_lt_const (hu i))]
    with n hn'
  let f := cubicBump (bumpScale n) (bumpScale_pos n)
  have hf := (isUnitBumpAt_cubicBump (bumpScale n) (bumpScale_pos n)).hasCompactSupport
  have hp := real_reflection hm b (.axis 0) c (fun i => shiftProbe (u i) f)
    (fun i => shift_compact (u i) hf)
    (fun i => shift_positive (u i) (bumpScale_pos n) (hn' i))
  refine hp.trans_eq (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_)
  unfold f
  rw [Wick.Normal.mirror, flip_shift, fieldPair_symm, (stationary hm b).pair_shift]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin.Covariance
end
