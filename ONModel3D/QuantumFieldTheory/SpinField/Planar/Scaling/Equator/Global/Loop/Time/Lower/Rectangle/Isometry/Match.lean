module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Isometry.Shift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Cone.Physical.Match

/-! Agreement of genuine readings after positive heat identifies flipped
observations on the physical Hilbert space. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Symmetry.Flip

open Filter MeasureTheory StatisticalMechanics
open Recovery.Plane.Cone
open Light.Plane (family nested nested_le Hilbert toWhole observe time count Framed toWhole_observe_heat)
open Light.Ultra (operator operators vector operator_ext operator_vector)
open Light.Wave (Layer On)
open NonGaussian (betaChi)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} (f : Flip)
    (hν : IsFreeBoundaryState betaChi ν)

theorem translate_apply (U : Ultrafilter ℕ) (T : operators (family ν)) (x : Ray.Ambient ν U) :
    operator U (f.reading hν T) (f.motion hν U x) = f.motion hν U (operator U T x) := by
  suffices operator U (f.reading hν T) * f.motion hν U = f.motion hν U * operator U T from
    DFunLike.congr_fun this x
  apply operator_ext U
  intro ξ
  change operator U (f.reading hν T) (f.motion hν U (vector U ξ)) =
    f.motion hν U (operator U T (vector U ξ))
  rw [motion_vector, operator_vector, operator_vector, motion_vector]
  apply congrArg (vector U)
  apply Subtype.ext
  funext i
  change f.unitary hν (T.val i (f.unitary hν (f.unitary hν (ξ.val i)))) =
    f.unitary hν (T.val i (ξ.val i))
  rw [f.twice]

variable {U : Ultrafilter ℕ} {W : Ultrafilter (ℕ × ℕ)}
    (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop) {t : ℕ → ℝ} (ht : Tendsto t U atTop)
    {P Q : Light.Patch} {X Y : operators Layer}

local notation "H" => Hilbert hν (nested_le U hW) ht
local notation "J" => toWhole hν hW ht
local notation "τ" => time hν (nested_le U hW) ht
local notation "obs" => observe hν (nested_le U hW) ht
local notation "ρX" => Light.Edge.genuine ν W

theorem compare_heat (hP : Framed (nested U W) t P) (hQ : Framed (nested U W) t Q)
    (hX : On (nested U W) P X) (hY : On (nested U W) Q Y)
    {T : operators (family ν)} (hy : ρX Y = f.reading hν T)
    (x : H) (h : Physical.Agrees hν t T (ρX X) (J x)) {s : ℝ} (hs : 0 < s) :
    τ ((s : ℂ) * Complex.I) (f.shift hν hW ht (obs X x)) =
      τ ((s : ℂ) * Complex.I) (obs Y (f.shift hν hW ht x)) := by
  have he : τ ((s : ℂ) * Complex.I) (f.shift hν hW ht (obs X x)) =
      f.shift hν hW ht (τ ((s : ℂ) * Complex.I) (obs X x)) :=
    DFunLike.congr_fun (f.shift_time hν hW ht (z := (s : ℂ) * Complex.I)
      (by simpa using hs.le)).eq.symm _
  rw [he]
  apply (J).injective
  rw [embed_shift, toWhole_observe_heat hν hW ht hs hP hX,
    toWhole_observe_heat hν hW ht hs hQ hY, embed_shift, hy]
  change f.motion hν U (Ray.smooth hν U (count t s) (operator U (ρX X) (J x))) =
    Ray.smooth hν U (count t s) (operator U (f.reading hν T) (f.motion hν U (J x)))
  rw [← h s hs, f.translate_apply hν U]
  exact DFunLike.congr_fun (f.motion_smooth hν U (count t s)).eq _

theorem compare (hP : Framed (nested U W) t P) (hQ : Framed (nested U W) t Q)
    (hX : On (nested U W) P X) (hY : On (nested U W) Q Y)
    {T : operators (family ν)} (hy : ρX Y = f.reading hν T)
    (x : H) (h : Physical.Agrees hν t T (ρX X) (J x)) :
    f.shift hν hW ht (obs X x) = obs Y (f.shift hν hW ht x) := by
  apply tendsto_nhds_unique (Ray.time_limit hν (nested_le U hW) ht _)
  refine (Ray.time_limit hν (nested_le U hW) ht _).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact (f.compare_heat hν hW ht hP hQ hX hY hy x h hs).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Symmetry.Flip
end
