module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Isometry.Whole.Unit

/-! Spatial flips fix the vacuum and commute with the transfer on the
time-zero Hilbert space. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Symmetry.Flip

open MeasureTheory StatisticalMechanics
open NonGaussian (betaChi)
open Light.Plane (Whole timeTranslate timeTranslate_ae forward forward_apply step)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}

theorem fixed (f : Flip) (hν : IsFreeBoundaryState betaChi ν) :
    f.unitary hν (UniqueCFT.Entropy.Planar.vacuum Recovery.Plane.face ν.toMeasure) =
      UniqueCFT.Entropy.Planar.vacuum Recovery.Plane.face ν.toMeasure := by
  let Ω := UniqueCFT.Entropy.Planar.vacuum Recovery.Plane.face ν.toMeasure
  have hΩ := UniqueCFT.Entropy.Planar.vacuum_ae Recovery.Plane.face ν.toMeasure
  apply Subtype.ext
  apply Lp.ext
  exact (f.unitary_ae hν Ω).trans
    (((f.preserving hν).quasiMeasurePreserving.ae_eq_comp hΩ).trans hΩ.symm)

private theorem ambient_time (f : Flip) (hν : IsFreeBoundaryState betaChi ν)
    (m : ℤ) (v : Lp ℂ 2 ν.toMeasure) :
    f.ambient hν (timeTranslate hν m v) = timeTranslate hν m (f.ambient hν v) := by
  have hs := Thermal.Bond.shift_preserves hν (Pi.single 0 m)
  have hf := f.preserving hν
  apply Lp.ext
  calc
    _ =ᵐ[ν.toMeasure] fun σ => v (shift (Pi.single 0 m) (σ ∘ f.lattice)) :=
      (f.ambient_ae hν _).trans (hf.quasiMeasurePreserving.ae_eq_comp (timeTranslate_ae hν m v))
    _ =ᵐ[ν.toMeasure] fun σ => v (shift (Pi.single 0 m) σ ∘ f.lattice) :=
      .of_forall fun σ => congrArg v (funext fun j => congrArg σ (f.lattice_shift m j))
    _ =ᵐ[ν.toMeasure] _ :=
      ((timeTranslate_ae hν m (f.ambient hν v)).trans
        (hs.quasiMeasurePreserving.ae_eq_comp (f.ambient_ae hν v))).symm

private theorem project_ambient (f : Flip) (hν : IsFreeBoundaryState betaChi ν)
    (v : Lp ℂ 2 ν.toMeasure) :
    f.unitary hν ((lpMeas ℂ ℂ Recovery.Plane.face 2 ν.toMeasure).orthogonalProjectionOnto v) =
      (lpMeas ℂ ℂ Recovery.Plane.face 2 ν.toMeasure).orthogonalProjectionOnto
        (f.ambient hν v) := by
  apply ext_inner_left ℂ
  intro x
  obtain ⟨y,rfl⟩ := (f.unitary hν).surjective x
  rw [(f.unitary hν).inner_map_map,
    Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left,
    Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
  change inner ℂ y.val v = inner ℂ (f.ambient hν y.val) (f.ambient hν v)
  exact ((f.ambient hν).inner_map_map _ _).symm

theorem forward_commute (f : Flip) (hν : IsFreeBoundaryState betaChi ν) (x : Whole ν) :
    f.unitary hν (forward hν x) = forward hν (f.unitary hν x) := by
  rw [forward_apply,forward_apply,project_ambient,ambient_time]
  rfl

theorem commute (f : Flip) (hν : IsFreeBoundaryState betaChi ν) (x : Whole ν) :
    f.unitary hν (step hν x) = step hν (f.unitary hν x) := by
  change f.unitary hν (forward hν (forward hν x)) = forward hν (forward hν (f.unitary hν x))
  rw [forward_commute,forward_commute]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Symmetry.Flip
end
