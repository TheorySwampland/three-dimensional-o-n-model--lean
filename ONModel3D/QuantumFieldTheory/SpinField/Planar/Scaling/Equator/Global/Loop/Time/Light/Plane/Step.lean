module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Atom
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Translate
public import UniqueCFT.Entropy.Planar.Space
public import Mathlib.Analysis.InnerProductSpace.Positive

/-! # The integer-time transfer on the infinite time-zero plane -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Plane

open Filter MeasureTheory StatisticalMechanics
open Stiffness.Markov (reindex mirror mirror_apply mirror_level)
open NonGaussian (betaChi)
open QFTInfra.LatticeMaximalCorrelation (axisReflection)
open scoped InnerProductSpace

local notation "Config" => SpinConfiguration 2
variable {ν : ProbabilityMeasure Config} (hν : IsFreeBoundaryState betaChi ν)

/-- Pullback by the time translation of the full configuration. -/
def timeTranslate (m : ℤ) : Lp ℂ 2 ν.toMeasure →ₗᵢ[ℂ] Lp ℂ 2 ν.toMeasure :=
  Lp.compMeasurePreservingₗᵢ ℂ _ (Thermal.Bond.shift_preserves hν (Pi.single 0 m))

theorem timeTranslate_ae (m : ℤ) (u : Lp ℂ 2 ν.toMeasure) :
    ⇑(timeTranslate hν m u) =ᵐ[ν.toMeasure] u ∘ shift (Pi.single 0 m) :=
  Lp.coeFn_compMeasurePreserving u (Thermal.Bond.shift_preserves hν (Pi.single 0 m))

theorem timeTranslate_zero (u : Lp ℂ 2 ν.toMeasure) : timeTranslate hν 0 u = u := by
  apply Lp.ext
  refine (timeTranslate_ae hν 0 u).trans (.of_forall fun σ => congrArg u ?_)
  funext j
  simp [shift]

theorem timeTranslate_add (m n : ℤ) (u : Lp ℂ 2 ν.toMeasure) :
    timeTranslate hν m (timeTranslate hν n u) = timeTranslate hν (m+n) u := by
  have he : shift (N := 2) (Pi.single 0 n) ∘ shift (Pi.single 0 m) = shift (Pi.single 0 (m+n)) := by
    funext σ j
    change σ ((Pi.single 0 m : Site) + (Pi.single 0 n + j)) = σ (Pi.single 0 (m+n) + j)
    rw [Pi.single_add,add_assoc]
  have hp := Thermal.Bond.shift_preserves hν (Pi.single 0 m)
  apply Lp.ext
  refine (timeTranslate_ae hν m _).trans
    ((hp.quasiMeasurePreserving.ae_eq_comp (timeTranslate_ae hν n u)).trans ?_)
  rw [Function.comp_assoc,he]
  exact (timeTranslate_ae hν (m+n) u).symm

/-- A single lattice time step compressed to the plane record. -/
def forward : Whole ν →L[ℂ] Whole ν :=
  (lpMeas ℂ ℂ Recovery.Plane.face 2 ν.toMeasure).orthogonalProjectionOnto.comp
    ((timeTranslate hν 1).toContinuousLinearMap.comp (lpMeas ℂ ℂ Recovery.Plane.face 2 ν.toMeasure).subtypeL)

theorem forward_apply (x : Whole ν) : forward hν x =
    (lpMeas ℂ ℂ Recovery.Plane.face 2 ν.toMeasure).orthogonalProjectionOnto (timeTranslate hν 1 x.val) := rfl

theorem forward_norm : ‖forward hν‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  rw [one_mul,forward_apply]
  exact (Submodule.norm_orthogonalProjectionOnto_apply_le _ _).trans_eq
    ((timeTranslate hν 1).norm_map x.val)

theorem forward_vacuum :
    forward hν (UniqueCFT.Entropy.Planar.vacuum Recovery.Plane.face ν.toMeasure) =
      UniqueCFT.Entropy.Planar.vacuum Recovery.Plane.face ν.toMeasure := by
  let Ω := UniqueCFT.Entropy.Planar.vacuum Recovery.Plane.face ν.toMeasure
  have hΩ := UniqueCFT.Entropy.Planar.vacuum_ae Recovery.Plane.face ν.toMeasure
  have hp := Thermal.Bond.shift_preserves hν (Pi.single 0 1)
  have he : timeTranslate hν 1 Ω.val = Ω.val := by
    apply Lp.ext
    exact (timeTranslate_ae hν 1 Ω.val).trans (hp.quasiMeasurePreserving.ae_eq_comp hΩ) |>.trans hΩ.symm
  rw [forward_apply,he]
  exact Submodule.orthogonalProjectionOnto_mem_subspace_eq_self Ω

private theorem reflect_preserves (hν : IsFreeBoundaryState betaChi ν) :
    MeasurePreserving (reindex (N := 2) (mirror 0 0)) ν.toMeasure ν.toMeasure :=
  Stiffness.Markov.mirror_preserving NonGaussian.Threshold.betaChi_pos (Recovery.Plane.phase hν) 0 0

private def reflect : Lp ℂ 2 ν.toMeasure →ₗᵢ[ℂ] Lp ℂ 2 ν.toMeasure :=
  Lp.compMeasurePreservingₗᵢ ℂ _ (reflect_preserves hν)

private theorem reflect_fix (x : Whole ν) : reflect hν x.val = x.val := by
  obtain ⟨g,hg,hx⟩ := mem_lpMeas_iff_aestronglyMeasurable.mp x.property
  have hp := reflect_preserves hν
  have he : g ∘ reindex (N := 2) (mirror 0 0) = g := funext fun σ =>
    CenterPlane.dependsOn_of_observed hg.measurable fun j hj => congrArg σ (mirror_level hj)
  apply Lp.ext
  refine (Lp.coeFn_compMeasurePreserving x.val hp).trans ((hp.quasiMeasurePreserving.ae_eq_comp hx).trans ?_)
  rw [he]
  exact hx.symm

private theorem reflect_translate (m : ℤ) (u : Lp ℂ 2 ν.toMeasure) :
    reflect hν (timeTranslate hν m u) = timeTranslate hν (-m) (reflect hν u) := by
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
  have hp := reflect_preserves hν
  have ht := Thermal.Bond.shift_preserves hν (Pi.single 0 (-m))
  have hl := (Lp.coeFn_compMeasurePreserving (timeTranslate hν m u) hp).trans
    (hp.quasiMeasurePreserving.ae_eq_comp (timeTranslate_ae hν m u))
  have hr := (timeTranslate_ae hν (-m) (reflect hν u)).trans
    (ht.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_compMeasurePreserving u hp))
  apply Lp.ext
  refine hl.trans ?_
  rw [Function.comp_assoc,he,← Function.comp_assoc]
  exact hr.symm

theorem forward_adjoint : (forward hν).adjoint = forward hν := by
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro x y
  rw [forward_apply,forward_apply,Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right,
    Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
  calc
    _ = inner ℂ (reflect hν (timeTranslate hν 1 x.val)) (reflect hν y.val) :=
      ((reflect hν).inner_map_map _ _).symm
    _ = inner ℂ (timeTranslate hν (-1) x.val) y.val := by
      rw [reflect_translate,reflect_fix hν x,reflect_fix hν y]
    _ = inner ℂ x.val (timeTranslate hν 1 y.val) := by
      rw [← (timeTranslate hν 1).inner_map_map, timeTranslate_add]
      norm_num [timeTranslate_zero]

/-- Two lattice time steps on the plane record. -/
def step : Whole ν →L[ℂ] Whole ν := forward hν * forward hν

theorem step_positive : (step hν).IsPositive := by
  change ((forward hν).comp (forward hν)).IsPositive
  simpa only [forward_adjoint hν] using ContinuousLinearMap.isPositive_self_comp_adjoint (forward hν)

theorem step_norm : ‖step hν‖ ≤ 1 :=
  (norm_mul_le (forward hν) (forward hν)).trans
    ((mul_le_of_le_one_left (norm_nonneg (forward hν)) (forward_norm hν)).trans (forward_norm hν))

theorem step_vacuum :
    step hν (UniqueCFT.Entropy.Planar.vacuum Recovery.Plane.face ν.toMeasure) =
      UniqueCFT.Entropy.Planar.vacuum Recovery.Plane.face ν.toMeasure := by
  change forward hν (forward hν _) = _
  simp only [forward_vacuum]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Plane
end
