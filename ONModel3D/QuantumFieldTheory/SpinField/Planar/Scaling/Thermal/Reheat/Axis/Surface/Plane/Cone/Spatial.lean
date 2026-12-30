module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Step
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Cone.Spatial

/-! Spatial translations on the actual infinite plane at one
temperature. They commute with translation in the time direction
and preserve the time-zero subspace. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Cone

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Equator.Loop.Time Equator.Loop.Time.Light
open Equator.Plane.Bridge (Config)
open Length (Band)
open scoped Topology InnerProductSpace

open CenterPlane
open Recovery.Plane.Cone (transverse_plane)

variable (β : Band)
local notation "μ" => ProbabilityMeasure.toMeasure (XY.freeState β)

def bulkTranslate (b : Site) : Lp ℂ 2 μ →ₗᵢ[ℂ] Lp ℂ 2 μ :=
  Lp.compMeasurePreservingₗᵢ ℂ _ (shift_preserves β b)

theorem bulkTranslate_ae (b : Site) (x : Lp ℂ 2 μ) :
    ⇑(bulkTranslate β b x) =ᵐ[μ] x ∘ shift b :=
  Lp.coeFn_compMeasurePreserving x (shift_preserves β b)

theorem bulkTranslate_time (m : ℤ) : bulkTranslate β (Pi.single 0 m) = timeTranslate β m := rfl

@[simp] theorem bulkTranslate_zero (x : Lp ℂ 2 μ) :
    bulkTranslate β 0 x = x := by
  apply Lp.ext
  refine (bulkTranslate_ae β 0 x).trans (.of_forall fun σ => congrArg x ?_)
  funext j
  simp [shift]

theorem bulkTranslate_add (b c : Site) (x : Lp ℂ 2 μ) :
    bulkTranslate β b (bulkTranslate β c x) = bulkTranslate β (b+c) x := by
  have hs : shift (N := 2) c ∘ shift b = shift (b+c) := by
    funext σ j
    change σ (b + (c + j)) = σ ((b+c) + j)
    rw [add_assoc]
  have hp := shift_preserves β b
  apply Lp.ext
  refine (bulkTranslate_ae β b _).trans
    ((hp.quasiMeasurePreserving.ae_eq_comp (bulkTranslate_ae β c x)).trans ?_)
  rw [Function.comp_assoc,hs]
  exact (bulkTranslate_ae β (b+c) x).symm

theorem bulkTranslate_inner (b : Site) (x y : Lp ℂ 2 μ) :
    inner ℂ (bulkTranslate β b x) y = inner ℂ x (bulkTranslate β (-b) y) := by
  have h := (bulkTranslate β b).inner_map_map x (bulkTranslate β (-b) y)
  rwa [bulkTranslate_add,add_neg_cancel,bulkTranslate_zero] at h
local notation "PlaneSpace" => lpMeas ℂ ℂ Recovery.Plane.face 2 μ

theorem bulkTranslate_mem (b : Site) (hb : b 0 = 0) (x : Whole β) :
    bulkTranslate β b x.val ∈ PlaneSpace := by
  obtain ⟨g,hg,hx⟩ := mem_lpMeas_iff_aestronglyMeasurable.mp x.property
  have hp := shift_preserves β b
  have hm : Measurable[Recovery.Plane.face] (g ∘ shift b) := by
    apply measurable_observed ((hg.measurable.mono Recovery.Plane.face_le le_rfl).comp hp.measurable)
    intro σ τ h
    apply dependsOn_of_observed hg.measurable
    intro j hj
    apply h
    change (b+j) 0 = 0
    simp [hb,show j 0 = 0 from hj]
  exact mem_lpMeas_iff_aestronglyMeasurable.mpr
    ⟨_,hm.stronglyMeasurable,(bulkTranslate_ae β b x.val).trans (hp.quasiMeasurePreserving.ae_eq_comp hx)⟩

def spatialIso (b : Site) (hb : b 0 = 0) : Whole β →ₗᵢ[ℂ] Whole β where
  toFun x := ⟨bulkTranslate β b x.val,bulkTranslate_mem β b hb x⟩
  map_add' x y := Subtype.ext ((bulkTranslate β b).map_add x.val y.val)
  map_smul' z x := Subtype.ext ((bulkTranslate β b).map_smul z x.val)
  norm_map' x := (bulkTranslate β b).norm_map x.val

def spatial (b : Site) (hb : b 0 = 0) : Whole β →L[ℂ] Whole β :=
  (spatialIso β b hb).toContinuousLinearMap

@[simp] theorem spatial_val (b : Site) (hb : b 0 = 0) (x : Whole β) :
    (spatial β b hb x).val = bulkTranslate β b x.val := rfl

theorem spatial_ae (b : Site) (hb : b 0 = 0) (x : Whole β) :
    ⇑(spatial β b hb x).val =ᵐ[μ] x.val ∘ shift b :=
  bulkTranslate_ae β b x.val

theorem spatial_pull (b : Site) (hb : b 0 = 0) (x : Whole β) :
    (spatial β b hb x).val = Recovery.Plane.Embedding.pull (shift_preserves β b) x.val := rfl

@[simp] theorem spatial_norm (b : Site) (hb : b 0 = 0) (x : Whole β) :
    ‖spatial β b hb x‖ = ‖x‖ :=
  (spatialIso β b hb).norm_map x

theorem spatial_opNorm_le (b : Site) (hb : b 0 = 0) : ‖spatial β b hb‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by rw [spatial_norm,one_mul]

@[simp] theorem spatial_zero : spatial β 0 (by simp) = 1 := by
  ext x : 1
  apply Subtype.ext
  exact bulkTranslate_zero β x.val

theorem spatial_add (b c : Site) (hb : b 0 = 0) (hc : c 0 = 0) :
    spatial β b hb * spatial β c hc = spatial β (b+c) (by simp [hb,hc]) := by
  ext x : 1
  apply Subtype.ext
  exact bulkTranslate_add β b c x.val

theorem spatial_commute (b c : Site) (hb : b 0 = 0) (hc : c 0 = 0) :
    Commute (spatial β b hb) (spatial β c hc) := by
  show spatial β b hb * spatial β c hc = spatial β c hc * spatial β b hb
  rw [spatial_add,spatial_add]
  congr 1
  exact add_comm b c

theorem spatial_pow (b : Site) (hb : b 0 = 0) (n : ℕ) :
    spatial β b hb ^ n = spatial β (n • b) (by simp [hb]) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,ih,spatial_add]
    congr 1
    exact (succ_nsmul b n).symm

theorem spatial_inner (b : Site) (hb : b 0 = 0) (x y : Whole β) :
    inner ℂ (spatial β b hb x) y = inner ℂ x (spatial β (-b) (by simp [hb]) y) :=
  bulkTranslate_inner β b x.val y.val

theorem spatial_adjoint (b : Site) (hb : b 0 = 0) :
    (spatial β b hb).adjoint = spatial β (-b) (by simp [hb]) := by
  ext x : 1
  apply ext_inner_right ℂ
  intro y
  rw [ContinuousLinearMap.adjoint_inner_left,spatial_inner]
  simp only [neg_neg]

theorem spatial_project (b : Site) (hb : b 0 = 0) (x : Lp ℂ 2 μ) :
    spatial β b hb ((PlaneSpace).orthogonalProjectionOnto x) =
      (PlaneSpace).orthogonalProjectionOnto (bulkTranslate β b x) := by
  apply ext_inner_right ℂ
  intro y
  calc
    _ = inner ℂ ((PlaneSpace).orthogonalProjectionOnto x)
      (spatial β (-b) (by simp [hb]) y) := spatial_inner β b hb _ _
    _ = inner ℂ x (bulkTranslate β (-b) y.val) :=
      Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right _ _
    _ = inner ℂ (bulkTranslate β b x) y.val := (bulkTranslate_inner β b x y.val).symm
    _ = _ := (Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right _ _).symm

theorem spatial_forward (b : Site) (hb : b 0 = 0) :
    Commute (spatial β b hb) (forward β) := by
  show spatial β b hb * forward β = forward β * spatial β b hb
  ext x : 1
  change spatial β b hb (forward β x) = forward β (spatial β b hb x)
  rw [forward_apply,forward_apply,spatial_project,spatial_val,← bulkTranslate_time β,
    bulkTranslate_add,bulkTranslate_add,add_comm b]

theorem spatial_step (b : Site) (hb : b 0 = 0) :
    Commute (spatial β b hb) (step β) :=
  (spatial_forward β b hb).mul_right (spatial_forward β b hb)

/-- The two transverse unit directions are coordinates one and two. -/
def U (i : Fin 2) : Whole β →L[ℂ] Whole β :=
  spatial β (Pi.single i.succ 1) (transverse_plane i 1)

theorem U_sq (i : Fin 2) :
    U β i ^ 2 = spatial β (Pi.single i.succ (2:ℤ)) (transverse_plane i 2) := by
  simpa only [U,pow_two,← Pi.single_add,show (1:ℤ)+1=2 by decide] using
    (spatial_add β (Pi.single i.succ 1) (Pi.single i.succ 1)
      (transverse_plane i 1) (transverse_plane i 1))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Cone
end
