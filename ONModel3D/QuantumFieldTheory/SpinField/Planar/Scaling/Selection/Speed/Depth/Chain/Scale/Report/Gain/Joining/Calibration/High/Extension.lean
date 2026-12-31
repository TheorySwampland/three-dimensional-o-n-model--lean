module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Panel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Profile

/-! The old square projection remains valid. For a larger auxiliary
template space it suffices to restrict the inverse to the retained band. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High

open Network.Flow Network.Flow.Slot

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {F : Frame κ} {u γ : ℝ} {η : Wide} {h : Room F u η γ} {p : Placement F u}
    {H U : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup U] [NormedSpace ℝ U]

def Profile.panel (m : Profile h p H U) : Panel h p H U where
  t := m.t
  f := m.f
  g := m.g
  D := m.D
  a := m.a
  L := m.L
  α := m.α
  β := m.β
  π := m.π
  i := m.i
  embed := m.e.symm.toContinuousLinearMap
  r := m.r
  v := m.v
  positive := m.positive
  radius := m.radius
  project y := (m.project _).trans (m.e.apply_symm_apply y)
  retract := m.retract
  injective := m.injective
  control := m.control
  split := m.split
  direct := m.direct
  ladder := m.ladder
  read := m.read
  unit := m.unit

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {M W : Submodule ℝ H} [CompleteSpace M] [CompleteSpace W]

theorem restrict_inverse (h : M ≤ W) (f : V →L[ℝ] H)
    (hf : Function.Bijective (W.orthogonalProjectionOnto.comp f)) :
    ∃ e : M →L[ℝ] V, ∀ y, M.orthogonalProjectionOnto (f (e y)) = y := by
  let R := ContinuousLinearEquiv.ofBijective (W.orthogonalProjectionOnto.comp f)
    (LinearMap.ker_eq_bot.mpr hf.1) (LinearMap.range_eq_top.mpr hf.2)
  let j := M.subtypeL.codRestrict W (fun x => h x.property)
  refine ⟨R.symm.toContinuousLinearMap.comp j,fun y => ?_⟩
  have he : W.orthogonalProjectionOnto (f (R.symm (j y))) = j y := R.apply_symm_apply _
  refine ext_inner_left ℝ fun x => ?_
  rw [M.inner_orthogonalProjectionOnto_eq_of_mem_left]
  exact ((W.inner_orthogonalProjectionOnto_eq_of_mem_left (j x) (f (R.symm (j y)))).symm.trans
    (congrArg (inner ℝ (j x)) he))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High
end
