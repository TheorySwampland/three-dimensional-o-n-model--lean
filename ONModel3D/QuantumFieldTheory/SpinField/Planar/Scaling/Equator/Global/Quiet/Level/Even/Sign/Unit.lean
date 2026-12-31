module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Even.Sign.Bit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Step

/-! Spin reversal acts unitarily on the genuine plane and fixes its vacuum. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Even.Sign

open MeasureTheory StatisticalMechanics CenterPlane
open NonGaussian (betaChi)
open Loop.Time.Light.Plane (Whole)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} (hν : IsFreeBoundaryState betaChi ν)

def ambient : Lp ℂ 2 ν.toMeasure →ₗᵢ[ℂ] Lp ℂ 2 ν.toMeasure :=
  Lp.compMeasurePreservingₗᵢ ℂ _ (preserving hν)

theorem ambient_ae (x : Lp ℂ 2 ν.toMeasure) :
    ⇑(ambient hν x) =ᵐ[ν.toMeasure] fun σ => x (reversal σ) :=
  Lp.coeFn_compMeasurePreserving x (preserving hν)

theorem ambient_twice (x : Lp ℂ 2 ν.toMeasure) : ambient hν (ambient hν x) = x := by
  apply Lp.ext
  refine (ambient_ae hν _).trans (((preserving hν).quasiMeasurePreserving.ae_eq_comp
    (ambient_ae hν x)).trans (.of_forall fun σ => ?_))
  exact congrArg x (reversal_twice σ)

theorem ambient_mem (x : Whole ν) :
    ambient hν x.val ∈ lpMeas ℂ ℂ Recovery.Plane.face 2 ν.toMeasure := by
  obtain ⟨g,hg,hx⟩ := mem_lpMeas_iff_aestronglyMeasurable.mp x.property
  have hp := preserving hν
  have hm : Measurable[Recovery.Plane.face] (fun σ => g (reversal σ)) := by
    apply measurable_observed ((hg.measurable.mono Recovery.Plane.face_le le_rfl).comp hp.measurable)
    intro σ τ hστ
    exact dependsOn_of_observed hg.measurable fun j hj =>
      congrArg (PhaseDiagram.rotateSpin (LinearIsometryEquiv.neg ℝ)) (hστ j hj)
  exact mem_lpMeas_iff_aestronglyMeasurable.mpr ⟨_,hm.stronglyMeasurable,
    (ambient_ae hν x.val).trans (hp.quasiMeasurePreserving.ae_eq_comp hx)⟩

def onWhole : Whole ν →ₗᵢ[ℂ] Whole ν where
  toFun x := ⟨ambient hν x.val,ambient_mem hν x⟩
  map_add' x y := Subtype.ext ((ambient hν).map_add x.val y.val)
  map_smul' c x := Subtype.ext ((ambient hν).map_smul c x.val)
  norm_map' x := (ambient hν).norm_map x.val

def unitary : Whole ν ≃ₗᵢ[ℂ] Whole ν :=
  LinearIsometryEquiv.ofSurjective (onWhole hν) fun x =>
    ⟨onWhole hν x,Subtype.ext (ambient_twice hν x.val)⟩

theorem unitary_ae (x : Whole ν) :
    ⇑(unitary hν x).val =ᵐ[ν.toMeasure] fun σ => x.val (reversal σ) :=
  ambient_ae hν x.val

theorem twice (x : Whole ν) : unitary hν (unitary hν x) = x :=
  Subtype.ext (ambient_twice hν x.val)

theorem fixed :
    unitary hν (UniqueCFT.Entropy.Planar.vacuum Recovery.Plane.face ν.toMeasure) =
      UniqueCFT.Entropy.Planar.vacuum Recovery.Plane.face ν.toMeasure := by
  let Ω := UniqueCFT.Entropy.Planar.vacuum Recovery.Plane.face ν.toMeasure
  have hΩ := UniqueCFT.Entropy.Planar.vacuum_ae Recovery.Plane.face ν.toMeasure
  apply Subtype.ext
  apply Lp.ext
  exact (unitary_ae hν Ω).trans
    (((preserving hν).quasiMeasurePreserving.ae_eq_comp hΩ).trans hΩ.symm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Even.Sign
end
