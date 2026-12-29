module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Low.Tree
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Low.Top
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Annulus.Symmetry.Physical.Primary
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Return
import Mathlib.Tactic.Linarith

/-! Every invariant low eigenvector of a physical cluster is
primary. Resolve it by any exterior calibration and use the
remote-word identity to get all depth comparisons. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Low

open Critical Reference Meet.Reading Filter
open Uniqueness.Rank.Radial.Wall.Read (space)
open Recovery.Letter.Restart.Symmetry (Group3)
open Annulus.Symmetry (fixed action)
open LocalTest (regular)
open scoped RealInnerProductSpace Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ d : ℝ} {m : ℕ} {v : Model Q Δ m A}
    {w : space Q Δ}

open Annulus.Symmetry (fixedEigen mem_eigen)
open Stress.Insertion.Radial (band_mono Lowest)
open NonGaussian (betaChi)

theorem Outer.observe (h : Outer v) (hd : d ≤ 3)
    (hw : w ∈ fixedEigen v.system v.orthogonal d) : Nonempty (Observation v d w) := by
  have he := mem_eigen.mp hw.1
  obtain ⟨e⟩ := h w (band_mono hd he.band)
  refine ⟨⟨e,hd,he,?_⟩⟩
  intro n f k hk
  cases k with
  | zero =>
    rw [pow_zero] at hk
    linarith only [hk,Nat.cast_nonneg (α := ℝ) n]
  | succ k => exact (tree v e.remote e.f f k hk).trans (e.integral f hk)

variable {ν : Collision.State} {S : LatticeFamily} {p : RealTest}

theorem lowest (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hQ : Q ∈ clusterLaws ν S p) (hd : d ≤ 3)
    (hw : w ∈ fixedEigen v.system v.orthogonal d) : Lowest w := by
  obtain ⟨a⟩ := Annulus.Symmetry.Physical.sample hν hS hp hQ v.system
  have hΔ := (Meet.Restart.Tagged.dimension hν hS hp hQ v.system.covariance).1
  exact (Annulus.Symmetry.Physical.primary v.system v.orthogonal a hΔ hd hw).2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Low
end
