module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.Algebra.Lift.Grid.Node
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Cone.Physical.Shift

/-! Matrix elements of the displaced positive-time evolution are limits of the corresponding lattice transfers. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Null

open Critical Filter MeasureTheory StatisticalMechanics
open NonGaussian (betaChi)
open Equator.Loop.Time.Light.Plane (Hilbert count family forward nested_le step step_norm time toWhole wholePower)
open Equator.Loop.Time.Light.Ultra (act act_apply inner_vector operator operator_vector sections vector)
open Recovery.Plane.Cone
open Stress.Fixed.Construction.Mesh.Rotation.Spectrum (across)
open scoped Topology InnerProductSpace

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {U : Ultrafilter ℕ}
    {W : Ultrafilter (ℕ × ℕ)} {t : ℕ → ℝ} {s : ℝ}

theorem node_pair_limit (hν : IsFreeBoundaryState betaChi ν)
    (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop) (ht : Tendsto t U atTop)
    (X Y : sections (family ν)) (x y : Hilbert hν (nested_le U hW) ht)
    (hx : vector U X = toWhole hν hW ht x) (hy : vector U Y = toWhole hν hW ht y)
    (hs : 0 < s) (a : ℝ) :
    Tendsto (fun n => ⟪X.val n, Recovery.Plane.Cone.spatial hν (across 0 (node t s a n)) (by simp)
      ((forward hν ^ (node t s a n 0).toNat) (Y.val n))⟫_ℂ) U
      (𝓝 ⟪x, Physical.shift hν hW ht ((a : ℂ) * Complex.I)
        (time hν (nested_le U hW) ht ((s : ℂ) * Complex.I) y)⟫_ℂ) := by
  let heatRows := wholePower (step hν) (step_norm hν) (count t s)
  let Z := Position.ride hν (Position.offset t ((a : ℂ) * Complex.I)) (act heatRows Y)
  have hZ :
      vector U Z = toWhole hν hW ht (Physical.shift hν hW ht ((a : ℂ) * Complex.I)
        (time hν (nested_le U hW) ht ((s : ℂ) * Complex.I) y)) := by
    rw [Physical.embed_shift, Physical.embed_heat hν hW ht hs, ← hy]
    change vector U Z = Position.motion hν U (Position.offset t ((a : ℂ) * Complex.I))
      (operator U heatRows (vector U Y))
    rw [operator_vector, Position.motion_vector]
  have h := inner_vector U X Z
  rw [hx, hZ, (toWhole hν hW ht).inner_map_map] at h
  refine h.congr fun n => ?_
  dsimp only [Z]
  simp only [Position.ride_apply, act_apply, node_across, node_time, Int.toNat_natCast]
  change ⟪X.val n, Position.transport hν (Position.offset t ((a : ℂ) * Complex.I) n)
    ((step hν ^ count t s n) (Y.val n))⟫_ℂ = _
  simp only [pow_mul, pow_two, Equator.Loop.Time.Light.Plane.step, Position.transport]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Null
end
