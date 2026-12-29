module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Low.Top
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Low.Lower
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Low.Middle
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Low.Curve
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Low.Least

/-! The root gradient of an invariant centered potential determines all
its physical readings up to energy three. Otherwise its least visible
energy would carry a nonzero vector, which every range excludes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Low

open Critical Reference Meet.Reading
open Uniqueness.Rank.Radial.Wall.Read (space)
open Letter.Packet.Field Letter.Packet.Field.Plane.Vertex
open Letter.Packet.Field.Low (Observation Outer)
open Annulus.Symmetry (fixedEigen)
open LocalTest (regular)
open NonGaussian (betaChi)
open Meet.Restart.Layer (gradient)

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ d : ℝ} {m : ℕ} {v : Model Q Δ m A}
    {x : regular v.fixed} {z w : space Q Δ}

variable {ν : Collision.State} {S : LatticeFamily} {p : RealTest}

theorem Leading.visible (h : Leading v x d z) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) (he : Outer v)
    (hz : gradient v.homogeneous v.estimates 0 x = 0) : z = 0 := by
  by_contra hn
  have h₁ := h.one_le hν hS hp hQ he hn
  have hj := Field.Plane.Vertex.joint v.system hν hS hp hQ
  obtain ⟨a⟩ := he.observe h.low h.mode
  refine hn ?_
  rcases h.low.eq_or_lt with rfl | hd
  · exact h.flat (by norm_num) hν hS hp hQ hj a (h.zero_top he hj hz)
  rcases lt_trichotomy d (3/2) with h₂ | rfl | h₂
  · exact h.lower h₁ h₂ he hj a hz
  · exact h.middle he hj a hz
  rcases le_or_gt d (5/2) with h₃ | h₃
  · exact h.curve h₂ h₃ he hj a hz
  exact h.upper h₃ hd hν hS hp hQ he hj a hz

theorem reading_zero (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hQ : Q ∈ clusterLaws ν S p) (he : Outer v) (hd : d ≤ 3)
    (hw : w ∈ fixedEigen v.system v.orthogonal d) (o : Observation v d w)
    (hx : x ∈ v.U.Sym v.fixed)
    (hz : gradient v.homogeneous v.estimates 0 x = 0) : o.read x = 0 := by
  by_contra hn
  obtain ⟨t,z,_,hz₀,h⟩ := leading hν hS hp hQ he hx hd hw o hn
  exact hz₀ (h.visible hν hS hp hQ he hz)

theorem low_zero (v : Model Q Δ m A) (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) (he : Outer v) (hd : d ≤ 3)
    (hw : w ∈ fixedEigen v.system v.orthogonal d) (o : Observation v d w)
    {x : v.U.Sym v.fixed}
    (hz : gradient v.homogeneous v.estimates 0 (v.U.I v.fixed x) = 0) : o.column x = 0 :=
  reading_zero hν hS hp hQ he hd hw o x.property hz

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Low
end
