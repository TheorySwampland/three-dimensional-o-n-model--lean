module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Cone.Spatial.Bulk
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Embedding.Pull

/-! Spatial shifts preserve the closed plane record and commute with
orthogonal projection and both lattice time transfers. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Cone

open MeasureTheory StatisticalMechanics CenterPlane
open NonGaussian (betaChi)
open Scaling.Thermal.Bond (shift_preserves)
open Scaling.Equator.Loop.Time.Light.Plane (Whole forward forward_apply step timeTranslate)
open scoped InnerProductSpace

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} (hν : IsFreeBoundaryState betaChi ν)

local notation "PlaneSpace" => lpMeas ℂ ℂ Recovery.Plane.face 2 ν.toMeasure

theorem bulkTranslate_mem (b : Site) (hb : b 0 = 0) (x : Whole ν) :
    bulkTranslate hν b x.val ∈ PlaneSpace := by
  obtain ⟨g,hg,hx⟩ := mem_lpMeas_iff_aestronglyMeasurable.mp x.property
  have hp := shift_preserves hν b
  have hm : Measurable[Recovery.Plane.face] (g ∘ shift b) := by
    apply measurable_observed ((hg.measurable.mono Recovery.Plane.face_le le_rfl).comp hp.measurable)
    intro σ τ h
    apply dependsOn_of_observed hg.measurable
    intro j hj
    apply h
    change (b+j) 0 = 0
    simp [hb,show j 0 = 0 from hj]
  exact mem_lpMeas_iff_aestronglyMeasurable.mpr
    ⟨_,hm.stronglyMeasurable,(bulkTranslate_ae hν b x.val).trans (hp.quasiMeasurePreserving.ae_eq_comp hx)⟩

def spatialIso (b : Site) (hb : b 0 = 0) : Whole ν →ₗᵢ[ℂ] Whole ν where
  toFun x := ⟨bulkTranslate hν b x.val,bulkTranslate_mem hν b hb x⟩
  map_add' x y := Subtype.ext ((bulkTranslate hν b).map_add x.val y.val)
  map_smul' z x := Subtype.ext ((bulkTranslate hν b).map_smul z x.val)
  norm_map' x := (bulkTranslate hν b).norm_map x.val

def spatial (b : Site) (hb : b 0 = 0) : Whole ν →L[ℂ] Whole ν :=
  (spatialIso hν b hb).toContinuousLinearMap

@[simp] theorem spatial_val (b : Site) (hb : b 0 = 0) (x : Whole ν) :
    (spatial hν b hb x).val = bulkTranslate hν b x.val := rfl

theorem spatial_ae (b : Site) (hb : b 0 = 0) (x : Whole ν) :
    ⇑(spatial hν b hb x).val =ᵐ[ν.toMeasure] x.val ∘ shift b :=
  bulkTranslate_ae hν b x.val

theorem spatial_pull (b : Site) (hb : b 0 = 0) (x : Whole ν) :
    (spatial hν b hb x).val = Embedding.pull (shift_preserves hν b) x.val := rfl

@[simp] theorem spatial_norm (b : Site) (hb : b 0 = 0) (x : Whole ν) :
    ‖spatial hν b hb x‖ = ‖x‖ :=
  (spatialIso hν b hb).norm_map x

theorem spatial_opNorm_le (b : Site) (hb : b 0 = 0) : ‖spatial hν b hb‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by rw [spatial_norm,one_mul]

@[simp] theorem spatial_zero : spatial hν 0 (by simp) = 1 := by
  ext x : 1
  apply Subtype.ext
  exact bulkTranslate_zero hν x.val

theorem spatial_add (b c : Site) (hb : b 0 = 0) (hc : c 0 = 0) :
    spatial hν b hb * spatial hν c hc = spatial hν (b+c) (by simp [hb,hc]) := by
  ext x : 1
  apply Subtype.ext
  exact bulkTranslate_add hν b c x.val

theorem spatial_commute (b c : Site) (hb : b 0 = 0) (hc : c 0 = 0) :
    Commute (spatial hν b hb) (spatial hν c hc) := by
  show spatial hν b hb * spatial hν c hc = spatial hν c hc * spatial hν b hb
  rw [spatial_add,spatial_add]
  congr 1
  exact add_comm b c

theorem spatial_pow (b : Site) (hb : b 0 = 0) (n : ℕ) :
    spatial hν b hb ^ n = spatial hν (n • b) (by simp [hb]) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,ih,spatial_add]
    congr 1
    exact (succ_nsmul b n).symm

theorem spatial_inner (b : Site) (hb : b 0 = 0) (x y : Whole ν) :
    inner ℂ (spatial hν b hb x) y = inner ℂ x (spatial hν (-b) (by simp [hb]) y) :=
  bulkTranslate_inner hν b x.val y.val

theorem spatial_adjoint (b : Site) (hb : b 0 = 0) :
    (spatial hν b hb).adjoint = spatial hν (-b) (by simp [hb]) := by
  ext x : 1
  apply ext_inner_right ℂ
  intro y
  rw [ContinuousLinearMap.adjoint_inner_left,spatial_inner]
  simp only [neg_neg]

theorem spatial_project (b : Site) (hb : b 0 = 0) (x : Lp ℂ 2 ν.toMeasure) :
    spatial hν b hb ((PlaneSpace).orthogonalProjectionOnto x) =
      (PlaneSpace).orthogonalProjectionOnto (bulkTranslate hν b x) := by
  apply ext_inner_right ℂ
  intro y
  calc
    _ = inner ℂ ((PlaneSpace).orthogonalProjectionOnto x)
      (spatial hν (-b) (by simp [hb]) y) := spatial_inner hν b hb _ _
    _ = inner ℂ x (bulkTranslate hν (-b) y.val) :=
      Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right _ _
    _ = inner ℂ (bulkTranslate hν b x) y.val := (bulkTranslate_inner hν b x y.val).symm
    _ = _ := (Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right _ _).symm

theorem spatial_forward (b : Site) (hb : b 0 = 0) :
    Commute (spatial hν b hb) (forward hν) := by
  show spatial hν b hb * forward hν = forward hν * spatial hν b hb
  ext x : 1
  change spatial hν b hb (forward hν x) = forward hν (spatial hν b hb x)
  rw [forward_apply,forward_apply,spatial_project,spatial_val,← bulkTranslate_time hν,
    bulkTranslate_add,bulkTranslate_add,add_comm b]

theorem spatial_step (b : Site) (hb : b 0 = 0) :
    Commute (spatial hν b hb) (step hν) :=
  (spatial_forward hν b hb).mul_right (spatial_forward hν b hb)

theorem transverse_plane (i : Fin 2) (a : ℤ) : (Pi.single i.succ a : Site) 0 = 0 := by
  rw [Pi.single_eq_of_ne (Fin.succ_ne_zero i).symm]

/-- The two transverse unit directions are coordinates one and two. -/
def U (i : Fin 2) : Whole ν →L[ℂ] Whole ν :=
  spatial hν (Pi.single i.succ 1) (transverse_plane i 1)

theorem U_sq (i : Fin 2) :
    U hν i ^ 2 = spatial hν (Pi.single i.succ (2:ℤ)) (transverse_plane i 2) := by
  simpa only [U,pow_two,← Pi.single_add,show (1:ℤ)+1=2 by decide] using
    (spatial_add hν (Pi.single i.succ 1) (Pi.single i.succ 1)
      (transverse_plane i 1) (transverse_plane i 1))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Cone
end
