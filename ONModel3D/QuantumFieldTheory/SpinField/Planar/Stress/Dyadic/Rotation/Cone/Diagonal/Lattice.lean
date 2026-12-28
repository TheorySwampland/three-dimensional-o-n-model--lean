module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Cone.Diagonal.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Spectrum.Read

/-!
# The axial correlation in two diagonal coordinates

The two face normals are orthogonal for their integer heights. The
parity shift belongs to the second local word, leaving both directions
of translation available for the diagonal transfer construction.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Cone.Diagonal

open MeasureTheory NonGaussian
open QFTInfra.LatticeMaximalCorrelation (Normal)
open Spectrum (HalfWord along)

variable {ν : Grid.Law} {t i : Fin 3}

theorem local_read (ν : Grid.Law) (w : HalfWord t) : Local ν w.read := by
  exact ⟨_,w.sites.finite_toSet,w.continuous_read.measurable,
    MemLp.of_bound w.continuous_read.aestronglyMeasurable 1
      (ae_of_all _ (Spectrum.evaluate_le w.letters)),w.read_local⟩

theorem axial_trace (hν : IsFreeBoundaryState betaChi ν) (hi : i ≠ t)
    (w : HalfWord t) (a : ℤ) :
    ∃ (N M : Normal) (F G : Observable), N.ht M.v = 0 ∧ M.ht N.v = 0 ∧
      Local ν F ∧ Local ν G ∧ diagonal (axial ν t i w) a = trace ν N.v M.v F G := by
  let N := Normal.diag t i hi.symm 1 (.inl rfl)
  let M := Normal.diag t i hi.symm (-1) (.inr rfl)
  have hw := local_read ν w
  refine ⟨N,M,flip (Normal.axis t) w.read, move (along t a) w.read, ?_, ?_,
    hw.flip hν _, hw.move hν _, ?_⟩
  · simp [N,M,hi,hi.symm]
  · simp [N,M,hi,hi.symm]
  funext s u
  have h : s • N.v + u • M.v + along t a = along t (a+s+u) + along i (s-u) := by
    funext k
    simp only [N,M,Normal.diag_v,along,Pi.smul_apply,Pi.add_apply,Pi.single_apply,smul_eq_mul]
    split_ifs <;> ring
  simp only [trace,move_move,h,flip,Normal.axis_mirror]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Cone.Diagonal
end
