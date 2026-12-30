module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Step

/-! One temperature row carries the genuine time-zero space of the
infinite free state. Compression of translation by one level is
self-adjoint, and its square is a positive vacuum-preserving contraction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Equator.Loop.Time Equator.Loop.Time.Light
open Equator.Plane.Bridge (Config)
open Length (Band)
open scoped Topology InnerProductSpace

open Stiffness.Markov (reindex mirror mirror_apply mirror_level)
open QFTInfra.LatticeMaximalCorrelation (axisReflection)

variable (β : Band)
local notation "μ" => ProbabilityMeasure.toMeasure (XY.freeState β)

abbrev Whole (β : Band) := Light.Plane.Whole (XY.freeState β)

theorem positive : 0 < β.val := (Length.in_band β.property).1

theorem phase : Stiffness.IsPhase β.val (XY.freeState β) := by
  refine ⟨XY.freeState_stationary (positive β).le,XY.freeState_gibbs _,?_⟩
  rw [magnetization_free (XY.freeState_free (positive β).le),norm_zero,
    zero_two_of_le (positive β) (β.property.2.trans NonGaussian.Threshold.betaChi_le_critical)]

theorem shift_preserves (x : Site) : MeasurePreserving (shift x) μ μ := (phase β).stationary x

def timeTranslate (m : ℤ) : Lp ℂ 2 μ →ₗᵢ[ℂ] Lp ℂ 2 μ :=
  Lp.compMeasurePreservingₗᵢ ℂ _ ((phase β).stationary (Pi.single 0 m))

theorem timeTranslate_ae (m : ℤ) (u : Lp ℂ 2 μ) :
    ⇑(timeTranslate β m u) =ᵐ[μ] u ∘ shift (Pi.single 0 m) :=
  Lp.coeFn_compMeasurePreserving u ((phase β).stationary _)

theorem timeTranslate_zero (u : Lp ℂ 2 μ) : timeTranslate β 0 u = u := by
  apply Lp.ext
  refine (timeTranslate_ae β 0 u).trans (.of_forall fun σ => congrArg u ?_)
  funext j
  simp [shift]

theorem timeTranslate_add (m n : ℤ) (u : Lp ℂ 2 μ) :
    timeTranslate β m (timeTranslate β n u) = timeTranslate β (m+n) u := by
  have he : shift (N := 2) (Pi.single 0 n) ∘ shift (Pi.single 0 m) = shift (Pi.single 0 (m+n)) := by
    funext σ j
    change σ ((Pi.single 0 m : Site) + (Pi.single 0 n + j)) = σ (Pi.single 0 (m+n) + j)
    rw [Pi.single_add,add_assoc]
  have hp := shift_preserves β (Pi.single 0 m)
  apply Lp.ext
  refine (timeTranslate_ae β m _).trans
    ((hp.quasiMeasurePreserving.ae_eq_comp (timeTranslate_ae β n u)).trans ?_)
  rw [Function.comp_assoc,he]
  exact (timeTranslate_ae β (m+n) u).symm

def forward : Whole β →L[ℂ] Whole β :=
  (lpMeas ℂ ℂ Recovery.Plane.face 2 μ).orthogonalProjectionOnto.comp
    ((timeTranslate β 1).toContinuousLinearMap.comp (lpMeas ℂ ℂ Recovery.Plane.face 2 μ).subtypeL)

theorem forward_apply (x : Whole β) : forward β x =
    (lpMeas ℂ ℂ Recovery.Plane.face 2 μ).orthogonalProjectionOnto (timeTranslate β 1 x.val) := rfl

theorem forward_norm : ‖forward β‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  rw [one_mul,forward_apply]
  exact (Submodule.norm_orthogonalProjectionOnto_apply_le _ _).trans
    ((timeTranslate β 1).norm_map x.val).le

def unitVector : Whole β := UniqueCFT.Entropy.Planar.vacuum Recovery.Plane.face μ

theorem forward_vacuum : forward β (unitVector β) = unitVector β := by
  have hΩ := UniqueCFT.Entropy.Planar.vacuum_ae Recovery.Plane.face μ
  have hp := shift_preserves β (Pi.single 0 1)
  have he : timeTranslate β 1 (unitVector β).val = (unitVector β).val := by
    apply Lp.ext
    exact (timeTranslate_ae β 1 _).trans (hp.quasiMeasurePreserving.ae_eq_comp hΩ) |>.trans hΩ.symm
  rw [forward_apply,he]
  exact Submodule.orthogonalProjectionOnto_mem_subspace_eq_self _

private theorem reflected :
    MeasurePreserving (reindex (N := 2) (mirror 0 0)) μ μ :=
  Stiffness.Markov.mirror_preserving (positive β) (phase β) 0 0

private def reflect : Lp ℂ 2 μ →ₗᵢ[ℂ] Lp ℂ 2 μ :=
  Lp.compMeasurePreservingₗᵢ ℂ _ (reflected β)

private theorem reflect_fixed (x : Whole β) : reflect β x.val = x.val := by
  obtain ⟨g,hg,hx⟩ := mem_lpMeas_iff_aestronglyMeasurable.mp x.property
  have he : g ∘ reindex (N := 2) (mirror 0 0) = g := funext fun σ =>
    CenterPlane.dependsOn_of_observed hg.measurable fun j hj => congrArg σ (mirror_level hj)
  apply Lp.ext
  have hp := reflected β
  refine (Lp.coeFn_compMeasurePreserving x.val hp).trans ((hp.quasiMeasurePreserving.ae_eq_comp hx).trans ?_)
  rw [he]
  exact hx.symm

private theorem reflect_shift (m : ℤ) (u : Lp ℂ 2 μ) :
    reflect β (timeTranslate β m u) = timeTranslate β (-m) (reflect β u) := by
  have he : shift (N := 2) (Pi.single 0 m) ∘ reindex (mirror 0 0) =
      reindex (mirror 0 0) ∘ shift (Pi.single 0 (-m)) := by
    funext σ j
    change σ (mirror 0 0 ((Pi.single 0 m : Site) + j)) = σ ((Pi.single 0 (-m) : Site) + mirror 0 0 j)
    apply congrArg σ
    funext k
    by_cases hk : k = 0
    · subst k
      simp [mirror_apply,add_comm]
    · simp [mirror,axisReflection,hk]
  have hp := reflected β
  have ht := shift_preserves β (Pi.single 0 (-m))
  have hl := (Lp.coeFn_compMeasurePreserving (timeTranslate β m u) hp).trans
    (hp.quasiMeasurePreserving.ae_eq_comp (timeTranslate_ae β m u))
  have hr := (timeTranslate_ae β (-m) (reflect β u)).trans
    (ht.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_compMeasurePreserving u hp))
  apply Lp.ext
  refine hl.trans ?_
  rw [Function.comp_assoc,he,← Function.comp_assoc]
  exact hr.symm

theorem forward_adjoint : (forward β).adjoint = forward β := by
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro x y
  rw [forward_apply,forward_apply,Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right,
    Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
  calc
    _ = inner ℂ (reflect β (timeTranslate β 1 x.val)) (reflect β y.val) :=
      ((reflect β).inner_map_map _ _).symm
    _ = inner ℂ (timeTranslate β (-1) x.val) y.val := by
      rw [reflect_shift,reflect_fixed β x,reflect_fixed β y]
    _ = inner ℂ x.val (timeTranslate β 1 y.val) := by
      rw [← (timeTranslate β 1).inner_map_map,timeTranslate_add]
      norm_num [timeTranslate_zero]

def step : Whole β →L[ℂ] Whole β := forward β * forward β

theorem step_positive : (step β).IsPositive := by
  change ((forward β).comp (forward β)).IsPositive
  simpa only [forward_adjoint β] using ContinuousLinearMap.isPositive_self_comp_adjoint (forward β)

theorem step_norm : ‖step β‖ ≤ 1 :=
  (norm_mul_le (forward β) (forward β)).trans
    ((mul_le_of_le_one_left (norm_nonneg (forward β)) (forward_norm β)).trans (forward_norm β))

theorem step_vacuum : step β (unitVector β) = unitVector β := by
  change forward β (forward β _) = _
  simp only [forward_vacuum]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane
end
