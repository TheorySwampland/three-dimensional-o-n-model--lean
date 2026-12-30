module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Narrow.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Speed.Mirror.Time.Compose
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sheet.Mirror.Time.Mirror.Span.Slab

/-! A bounded classical slab gives a contraction on each
time-zero space. The same contraction is the insertion associated
to the slab as a time interval. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Narrow

open Critical Filter MeasureTheory StatisticalMechanics.PhaseDiagram
open Equator.Plane.Bridge (Config)
open Length (Band)
open StatisticalMechanics CenterPlane
open Stiffness.Markov (lower upper)
open Recovery.Plane (face)
open Recovery.Plane.Sheet (Strip mul mul_norm mul_ae mul_adjoint)
open Recovery.Plane.Sheet.Mirror.Time (SlabRead Bounded project project_ext project_test
  project_inner readLp readLp_inner readLp_ae translate translate_lower translate_upper
  translate_add translate_zero translated_bounded translated_measurable observe_congr
  future_after_nonneg future_at_zero)
open Surface.Plane (Whole timeTranslate timeTranslate_zero timeTranslate_add timeTranslate_ae)
open Surface.Plane.Speed.Mirror.Time (Span cross_inner translate_inner)
open scoped ComplexInnerProductSpace ComplexConjugate
open scoped Topology

variable (β : Band)
local notation "μ" => ProbabilityMeasure.toMeasure (XY.freeState β)

section Operator

variable (w : ℕ) (F : Config → ℝ) (hF : Measurable F) (hb : ∀ σ, |F σ| ≤ 1)

local notation "E" => (lpMeas ℂ ℂ face 2 μ)

def slab : Whole β →L[ℂ] Whole β :=
  (E).orthogonalProjectionOnto.comp ((mul μ F hF hb).comp
    ((timeTranslate β w).toContinuousLinearMap.comp (E).subtypeL))

theorem slab_apply (x : Whole β) :
    slab β w F hF hb x = (E).orthogonalProjectionOnto
      (mul μ F hF hb (timeTranslate β w x.val)) := rfl

theorem slab_norm : ‖slab β w F hF hb‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  rw [one_mul,slab_apply]
  refine (Submodule.norm_orthogonalProjectionOnto_apply_le _ _).trans ?_
  refine ((mul μ F hF hb).le_of_opNorm_le (mul_norm _ _ _ _) _).trans ?_
  rw [one_mul,LinearIsometry.norm_map]
  exact le_rfl

theorem slab_inner (x y : Whole β) :
    ⟪x,slab β w F hF hb y⟫ =
      ⟪x.val,mul μ F hF hb (timeTranslate β w y.val)⟫ :=
  Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left _ _

theorem slab_adjoint_apply (x : Whole β) :
    (slab β w F hF hb).adjoint x = (E).orthogonalProjectionOnto
      (timeTranslate β (-(w : ℤ)) (mul μ F hF hb x.val)) := by
  apply ext_inner_right ℂ
  intro y
  rw [ContinuousLinearMap.adjoint_inner_left,slab_inner,
    Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right,
    ← (timeTranslate β (w:ℤ)).inner_map_map
      (timeTranslate β (-(w:ℤ)) (mul μ F hF hb x.val)) y.val,
    timeTranslate_add,add_neg_cancel,timeTranslate_zero,
    ← ContinuousLinearMap.adjoint_inner_left,mul_adjoint]

end Operator

theorem apply_project {w : ℕ} (D : SlabRead w) (V : Config → ℂ)
    (hV : Measurable[observed 2 (upper 0 0)] V) (hb : Bounded V) :
    project (readLp (XY.freeState β) (fun σ => D.complex σ * translate w V σ) (D.future.mul (future_after_nonneg hV))
      (D.bounded.mul (hb.comp _))) = slab β w D.value D.measurable D.bound (project (readLp (XY.freeState β) V hV hb)) := by
  apply project_ext (XY.freeState β)
  intro U hU bU
  let u := readLp (XY.freeState β) U hU bU
  let v := readLp (XY.freeState β) V hV hb
  let M := Recovery.Plane.Sheet.mul μ D.value D.measurable D.bound
  let X := fun σ => D.complex σ * U σ
  have hu : ⇑(M u) =ᵐ[μ] X := by
    filter_upwards [mul_ae μ D.value D.measurable D.bound u,readLp_ae (XY.freeState β) U hU bU]
      with σ hσ huσ
    change (M u) σ = D.complex σ * u σ at hσ
    rwa [huσ] at hσ
  have hmX : Measurable[observed 2 (lower 0 w)] X := by
    refine (Complex.continuous_ofReal.measurable.comp D.lower_read).mul (hU.mono (observed_mono ?_) le_rfl)
    intro x hx
    change x 0 ≤ (w:ℤ)
    rw [show x 0 = 0 from hx]
    exact Int.natCast_nonneg w
  have haX : Measurable[observed 2 (lower 0 0)] (translate (-(w:ℤ)) X) := by
    have h := translate_lower hmX (-(w:ℤ))
    rw [show -(w:ℤ)+(w:ℤ) = 0 by omega] at h
    exact h
  have hp := Surface.Plane.shift_preserves β (Pi.single 0 (-(w:ℤ)))
  have hXM : timeTranslate β (-(w:ℤ)) (M u) ∈ lpMeas ℂ ℂ (observed 2 (lower 0 0)) 2 μ :=
    mem_lpMeas_iff_aestronglyMeasurable.mpr ⟨_,haX.stronglyMeasurable,
      (timeTranslate_ae β _ _).trans (hp.quasiMeasurePreserving.ae_eq_comp hu)⟩
  have hv : v ∈ lpMeas ℂ ℂ (observed 2 (upper 0 0)) 2 μ :=
    mem_lpMeas_iff_aestronglyMeasurable.mpr ⟨_,hV.stronglyMeasurable,readLp_ae (XY.freeState β) V hV hb⟩
  rw [project_inner,slab_inner,project_test (XY.freeState β) U hU bU,readLp_inner]
  change _ = ⟪u,M (timeTranslate β w (project v).val)⟫
  rw [← ContinuousLinearMap.adjoint_inner_left,show M.adjoint = M from mul_adjoint _ _ _ _]
  calc
    _ = ⟪M u,timeTranslate β w v⟫ := by
      rw [L2.inner_def]
      apply integral_congr_ae
      have hp' := Surface.Plane.shift_preserves β (Pi.single 0 (w:ℤ))
      filter_upwards [hu,(timeTranslate_ae β w v).trans (hp'.quasiMeasurePreserving.ae_eq_comp
        (readLp_ae (XY.freeState β) V hV hb))] with σ h₁ h₂
      rw [h₁,h₂,RCLike.inner_apply',starRingEnd_apply]
      simp only [X,Recovery.Plane.Sheet.Mirror.Time.translate,Function.comp_apply,star_mul,SlabRead.complex,Complex.star_def,
        Complex.conj_ofReal,mul_assoc]
    _ = _ := by
      rw [translate_inner,translate_inner]
      exact cross_inner β hXM hv

def span {w : ℕ} (D : SlabRead w) :
    Span β w (slab β w D.value D.measurable D.bound) where
  value := D.complex
  measurable := Complex.continuous_ofReal.measurable.comp
    (D.interval.mono (observed_mono (fun x hx => by
      change 0 ≤ x 0 ∧ x 0 ≤ (w:ℤ) at hx
      change 0 ≤ x 0 ∧ x 0 ≤ (w:ℤ)+1
      omega)) le_rfl)
  bounded := D.bounded
  inserts := by
    intro V hV hb
    let W := translate (-(w:ℤ)) V
    have hW : Measurable[observed 2 (upper 0 1)] W := by
      have h := translate_upper hV (-(w:ℤ))
      rw [show -(w:ℤ)+((w:ℤ)+1) = 1 by omega] at h
      exact h
    have hbW : Bounded W := translated_bounded _ hb
    have he : translate w W = V := by
      dsimp only [W]
      rw [Recovery.Plane.Sheet.Mirror.Time.translate_add,add_neg_cancel,Recovery.Plane.Sheet.Mirror.Time.translate_zero]
    have he' : (fun σ => D.complex σ * V σ) = fun σ => D.complex σ * translate w W σ := by rw [he]
    have hG := (D.future.mono (observed_le 2 _) le_rfl).mul
      (translated_measurable w (hW.mono (observed_le 2 _) le_rfl))
    exact (observe_congr he' _ hG _ (D.bounded.mul (translated_bounded _ hbW))).trans
      (apply_project β D W (future_at_zero hW) hbW)


variable {a : ℕ → Spacing} {K : Set ℂ}

def row (A : Strip a K) (n : ℕ) : Whole β →L[ℂ] Whole β :=
  slab β (A.w n) (A.F n) (A.measurable n) (A.bound n)

theorem row_norm (A : Strip a K) (n : ℕ) : ‖row β A n‖ ≤ 1 :=
  slab_norm β (A.w n) (A.F n) (A.measurable n) (A.bound n)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Narrow
end
