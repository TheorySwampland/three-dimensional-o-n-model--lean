module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Rotation.Frame
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Rotation.Hankel

/-! The cubic bump is invariant under each coordinate and diagonal
reflection. The same delay keeps its translated support strictly on
the positive side for all three frames. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Rotation

open QFTInfra.Foundation
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (CubicLabel FieldMirror PacketNormal SpaceTimeHankelPositive
    coordinateFieldMirror diagonalFieldMirror negativeDiagonalFieldMirror
    coordinatePacketTransverse coordinatePacketTransverse_reflect
    diagonalPacketTransverse_apply diagonalPacketTransverse_reflect
    negativeDiagonalPacketTransverse_apply negativeDiagonalPacketTransverse_reflect)

local notation "E" => EuclideanSpace ℝ (Fin 2)

variable {P : Pair}

private theorem frame_hankel {m : FieldMirror} {v : Point 2} (hs : Stationary P)
    (hp : MirrorPositive P m) (hn : PacketNormal m v) {d r : ℝ}
    (hr : 0 < r) (hd : 8*r ≤ d) (a : CubicLabel)
    (ha : ∀ x, a.pointEquiv x = m.reflect x) (T : E → Point 2)
    (hsub : ∀ y z, T (y - z) = T y - T z) (href : ∀ y, m.reflect (T y) = T y)
    (hv : m.level v = 1)
    (hside : ∀ x : Point 2, (∀ k, |x k| ≤ r) → -(2*r) ≤ m.level x) :
    SpaceTimeHankelPositive (fun t y => (smoothed P r hr ((d+t) • v + T y) : ℂ)) := by
  have hu := isUnitBumpAt_cubicBump r hr
  refine smear_hankel hs hp hn T hsub (fun y => hn.level_eq_zero_of_fixed (href y)) href
    (d := d) (by linarith) _ hu.hasCompactSupport ?_ ?_
  · intro x
    rw [← ha,cubicBump_invariant]
  · intro x hx
    have hl := Metric.mem_closedBall.mp (hu.support hx)
    rw [dist_zero_right] at hl
    have hx' (k) : |x k| ≤ r := (norm_le_pi_norm x k).trans hl
    rw [hv,mul_one]
    exact lt_of_lt_of_le (by linarith) (hside x hx')

theorem smoothed_axis_hankel (hs : Stationary P) (i : Fin 3)
    (hp : MirrorPositive P (coordinateFieldMirror i)) {d r : ℝ}
    (hr : 0 < r) (hd : 8*r ≤ d) :
    SpaceTimeHankelPositive (fun t y =>
      (smoothed P r hr ((d+t) • axis i + coordinatePacketTransverse i y) : ℂ)) := by
  refine frame_hankel hs hp (axis_forward i) hr hd (CubicLabel.coordinate i)
    (CubicLabel.coordinate_pointEquiv i) (coordinatePacketTransverse i)
    (map_sub _) (coordinatePacketTransverse_reflect i) ?_ ?_
  · simp [coordinateFieldMirror,axis]
  · intro x hx
    change -(2*r) ≤ x i
    linarith [(abs_le.mp (hx i)).1]

private theorem fixed_half {m : FieldMirror} {v w : Point 2} {T : E →L[ℝ] Point 2}
    (he : ∀ y, T y = y 0 • ((Real.sqrt 2)⁻¹ • v) + y 1 • w)
    (ht : ∀ y, m.reflect (T y) = T y) :
    m.reflect ((1/2 : ℝ) • v) = (1/2 : ℝ) • v := by
  let u : E := EuclideanSpace.single 0 (Real.sqrt 2 / 2)
  have hu : T u = (1/2 : ℝ) • v := by
    rw [he,show u 0 = Real.sqrt 2 / 2 by simp [u],show u 1 = 0 by simp [u],
      zero_smul,add_zero,smul_smul,show Real.sqrt 2 / 2 * (Real.sqrt 2)⁻¹ = 1 / 2 by field_simp]
  rw [← hu,ht]

theorem smoothed_plus_hankel (hs : Stationary P) (i j : Fin 3) (hij : i ≠ j)
    (hp : MirrorPositive P (negativeDiagonalFieldMirror i j hij)) {d r : ℝ}
    (hr : 0 < r) (hd : 8*r ≤ d) :
    SpaceTimeHankelPositive (fun t (y : E) =>
      (smoothed P r hr ((d+t) • plus i j + (y 0) • minus i j) : ℂ)) := by
  refine frame_hankel hs hp (plus_forward hij) hr hd (CubicLabel.negativeDiagonal i j)
    (CubicLabel.negativeDiagonal_pointEquiv i j hij) (fun y => (y 0) • minus i j)
    (fun y z => by rw [PiLp.sub_apply,sub_smul]) ?_ ?_ ?_
  · intro y
    rw [map_smul]
    exact congrArg ((y 0) • ·) (fixed_half (negativeDiagonalPacketTransverse_apply i j hij)
      (negativeDiagonalPacketTransverse_reflect i j hij))
  · norm_num [negativeDiagonalFieldMirror,plus,axis,hij,hij.symm]
  · intro x hx
    change -(2*r) ≤ x i + x j
    linarith [(abs_le.mp (hx i)).1,(abs_le.mp (hx j)).1]

theorem smoothed_minus_hankel (hs : Stationary P) (i j : Fin 3) (hij : i ≠ j)
    (hp : MirrorPositive P (diagonalFieldMirror i j hij)) {d r : ℝ}
    (hr : 0 < r) (hd : 8*r ≤ d) :
    SpaceTimeHankelPositive (fun t (y : E) =>
      (smoothed P r hr ((d+t) • minus i j + (y 0) • plus i j) : ℂ)) := by
  refine frame_hankel hs hp (minus_forward hij) hr hd (CubicLabel.diagonal i j)
    (CubicLabel.diagonal_pointEquiv i j hij) (fun y => (y 0) • plus i j)
    (fun y z => by rw [PiLp.sub_apply,sub_smul]) ?_ ?_ ?_
  · intro y
    rw [map_smul]
    exact congrArg ((y 0) • ·) (fixed_half (diagonalPacketTransverse_apply i j hij)
      (diagonalPacketTransverse_reflect i j hij))
  · norm_num [diagonalFieldMirror,minus,axis,hij,hij.symm]
  · intro x hx
    change -(2*r) ≤ x i - x j
    linarith [(abs_le.mp (hx i)).1,(abs_le.mp (hx j)).2]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Rotation
end
