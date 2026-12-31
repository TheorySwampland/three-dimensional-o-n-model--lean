module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Even.Sign.Unit

/-! Reversal commutes with time translation, hence with the two-step transfer. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Even.Sign

open MeasureTheory StatisticalMechanics
open NonGaussian (betaChi)
open Loop.Time.Light.Plane (Whole timeTranslate timeTranslate_ae forward forward_apply step)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} (hν : IsFreeBoundaryState betaChi ν)

private theorem ambient_time (m : ℤ) (v : Lp ℂ 2 ν.toMeasure) :
    ambient hν (timeTranslate hν m v) = timeTranslate hν m (ambient hν v) := by
  have hs := Thermal.Bond.shift_preserves hν (Pi.single 0 m)
  apply Lp.ext
  exact ((ambient_ae hν _).trans
    ((preserving hν).quasiMeasurePreserving.ae_eq_comp (timeTranslate_ae hν m v))).trans
    ((timeTranslate_ae hν m (ambient hν v)).trans
      (hs.quasiMeasurePreserving.ae_eq_comp (ambient_ae hν v))).symm

private theorem project_ambient (v : Lp ℂ 2 ν.toMeasure) :
    unitary hν ((lpMeas ℂ ℂ Recovery.Plane.face 2 ν.toMeasure).orthogonalProjectionOnto v) =
      (lpMeas ℂ ℂ Recovery.Plane.face 2 ν.toMeasure).orthogonalProjectionOnto (ambient hν v) := by
  apply ext_inner_left ℂ
  intro x
  obtain ⟨y,rfl⟩ := (unitary hν).surjective x
  rw [(unitary hν).inner_map_map,
    Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left,
    Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
  exact ((ambient hν).inner_map_map y.val v).symm

theorem forward_commute (x : Whole ν) :
    unitary hν (forward hν x) = forward hν (unitary hν x) := by
  rw [forward_apply,forward_apply,project_ambient,ambient_time]
  rfl

theorem commute (x : Whole ν) :
    unitary hν (step hν x) = step hν (unitary hν x) := by
  change unitary hν (forward hν (forward hν x)) = forward hν (forward hν (unitary hν x))
  rw [forward_commute,forward_commute]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Even.Sign
