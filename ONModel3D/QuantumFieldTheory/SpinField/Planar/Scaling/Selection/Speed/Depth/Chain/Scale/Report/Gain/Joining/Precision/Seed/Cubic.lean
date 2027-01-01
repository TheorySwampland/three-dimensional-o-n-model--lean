module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Low.Experiment.Basis

/-! The cubic block may be read in the specified template basis.
The lower spectral tests are kept unchanged. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Low

open Critical Reference Meet.Reading
open Uniqueness.Rank.Radial.Wall.Read (space)
open Annulus.Symmetry (fixed fixedEigen)
open Stress.Insertion.Radial (Lowest)
open NonGaussian (betaChi)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped RealInnerProductSpace Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m r : ℕ} {v : Model Q Δ m A}
    (B : OrthonormalBasis (Fin r) ℝ (fixedEigen v.system v.orthogonal 3))

theorem perpendicular (x : space Q Δ) (h : ∀ i, ⟪x,(B i).val⟫ = 0)
    (z : fixedEigen v.system v.orthogonal 3) : ⟪x,z.val⟫ = 0 := by
  have hz : ∑ i, B.repr z i • (B i).val = z.val := by
    simpa only [map_sum,map_smul] using!
      congrArg (fixedEigen v.system v.orthogonal 3).subtype (B.sum_repr z)
  rw [← hz,inner_sum]
  exact Finset.sum_eq_zero fun i _ => by rw [real_inner_smul_right,h,mul_zero]

theorem basis_below :
    ∃ (l : ℕ) (y : Fin l → space Q Δ) (d : Fin l → ℝ),
      (∀ i, 0 ≤ d i ∧ d i < 3 ∧ y i ∈ fixedEigen v.system v.orthogonal (d i)) ∧
      (∀ x ∈ fixed v.system v.orthogonal, (∀ i, ⟪x,(B i).val⟫ = 0) →
        (∀ i, ⟪x,y i⟫ = 0) → x ∈ (band Q Δ)ᗮ) := by
  obtain ⟨_,l,z,y,d,hz,_,hy,hb⟩ := basis v.system v.orthogonal
  exact ⟨l,y,d,hy,fun x hx h h' =>
    hb x hx (fun i => perpendicular (v := v) B x h ⟨z i,hz i⟩) h'⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Low
end
