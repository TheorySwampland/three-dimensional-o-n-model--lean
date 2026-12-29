module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Low.Average
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Low.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Correction

/-! Energy readings fixed under the physical symmetry can be
evaluated before projecting a regular test to that symmetry. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Low.Observation

open Critical Reference Meet.Reading Filter
open Uniqueness.Rank.Radial.Wall.Read (space)
open Recovery.Letter.Restart.Symmetry (Group3)
open Annulus.Symmetry (fixed action)
open LocalTest (regular)
open scoped RealInnerProductSpace Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ d : ℝ} {m : ℕ} {v : Model Q Δ m A}
    {w : space Q Δ} (a : Observation v d w)

theorem rotate (hw : w ∈ fixed v.system v.orthogonal) (g : Group3) (x : regular v.fixed) :
    a.read (v.U.onTest v.fixed g x) = a.read x := by
  rw [← (a.controlled.read_sum _).tsum_eq,← (a.controlled.read_sum x).tsum_eq]
  apply tsum_congr
  intro n
  have he : piece (v.U.onTest v.fixed g x) n = v.U.onTest v.fixed g (piece x n) :=
    Subtype.ext (v.U.operator_slice v.fixed g n x.val)
  obtain ⟨f,hf⟩ := v.representative (piece x n) (piece_local x n)
  rw [he,a.local_read (onTest v hf g),a.local_read hf,rotated]
  have h : action v.system v.orthogonal g w = w := hw g
  have hi := (action v.system v.orthogonal g).inner_map_map ((v.cylinder f).read v.system) w
  rw [h] at hi
  rw [hi]

theorem retract (hw : w ∈ fixed v.system v.orthogonal) (hd : 0 < d)
    (x : regular v.fixed) :
    a.read (v.U.I v.fixed (v.U.C v.estimates x)) = a.read x :=
  v.U.read_C v.estimates a.read (a.constant hd) (a.rotate hw) x

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Low.Observation
end
