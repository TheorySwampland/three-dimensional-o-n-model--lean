module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Test
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Reflection.Positive
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Mirror.Positive

/-! A reflected experiment on the original cluster law may use complex observables. Positivity is imposed only on the original field, before the tilt. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining

namespace Spherical

open Critical MeasureTheory QFTInfra.Foundation Stress
open Critical.Interaction (Kernel)
open Stress.Shear.Net
open Stress.Shear.Positive (vacuum)
open scoped RealInnerProductSpace

variable {Q : FieldLaw 2} {K : Kernel 2} {Δ : ℝ}

open NonGaussian Filter
open Equator.Rigid (normalizedLaw)
open Letter.Packet.Field (Model)
open Letter.Packet.Field.Plane (above mirrorField mirror_positive mirror_preserving mirror_twice)
open Planar.Recovery.Strong.Magnetic (info info_le)
open scoped ComplexConjugate

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {m : ℕ} (v : Model Q Δ m A)
    {ν : Collision.State} {S : LatticeFamily} {p : RealTest}

def Base (μ : FieldLaw 2) : Prop :=
  ∀ F : Field 2 → ℂ, Measurable[info above] F → (∃ C, ∀ ω, ‖F ω‖ ≤ C) →
    (∫ ω, conj (F (mirrorField ω)) * F ω ∂μ.toMeasure) ∈ Reference.Reflection.positive

include v in
private theorem real_part (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p)
    (X : Field 2 → ℝ) (hx : Measurable[info above] X)
    (hm : MemLp X 2 (normalizedLaw Q).toMeasure) :
    0 ≤ ∫ ω, X (mirrorField ω) * X ω ∂(normalizedLaw Q).toMeasure := by
  let Y := hm.toLp X
  have hy : AEStronglyMeasurable[info above] Y (normalizedLaw Q).toMeasure :=
    hx.stronglyMeasurable.aestronglyMeasurable.congr hm.coeFn_toLp.symm
  let Z := Lp.compMeasurePreservingₗᵢ ℝ mirrorField (mirror_preserving v) Y
  have hz : ⇑Z =ᵐ[(normalizedLaw Q).toMeasure] X ∘ mirrorField :=
    (Lp.coeFn_compMeasurePreserving _ (mirror_preserving v)).trans
      ((mirror_preserving v).quasiMeasurePreserving.ae_eq_comp hm.coeFn_toLp)
  refine (mirror_positive v hν hS hp hQ hy).trans_eq ?_
  rw [real_inner_comm]
  exact inner_ae hz hm.coeFn_toLp

private theorem imag_zero {μ : FieldLaw 2}
    (h : MeasurePreserving mirrorField μ.toMeasure μ.toMeasure)
    (F : Field 2 → ℂ) (hf : Measurable F) :
    (∫ ω, conj (F (mirrorField ω)) * F ω ∂μ.toMeasure).im = 0 := by
  let Y (ω : Field 2) := conj (F (mirrorField ω)) * F ω
  have hy : Measurable Y :=
    (Complex.continuous_conj.measurable.comp (hf.comp h.measurable)).mul hf
  have he : conj (∫ ω, Y ω ∂μ.toMeasure) = ∫ ω, Y ω ∂μ.toMeasure := by
    rw [← integral_conj]
    have ht := integral_map (μ := μ.toMeasure) h.measurable.aemeasurable hy.aestronglyMeasurable
    rw [h.map_eq] at ht
    refine Eq.trans ?_ ht.symm
    exact integral_congr_ae (.of_forall fun ω => by simp [Y,mirror_twice,mul_comm])
  have hi := congrArg Complex.im he
  rw [Complex.conj_im] at hi
  change (∫ ω, Y ω ∂μ.toMeasure).im = 0
  linarith only [hi]

include v in
theorem base (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) :
    Base (normalizedLaw Q) := by
  intro F hF hC
  obtain ⟨C,hC⟩ := hC
  have hf := hF.mono (info_le _) le_rfl
  have hu := mirror_preserving v
  refine ⟨imag_zero hu F hf,?_⟩
  let Y (ω : Field 2) := conj (F (mirrorField ω)) * F ω
  have hi : Integrable Y (normalizedLaw Q).toMeasure := by
    have hy : Measurable Y :=
      (Complex.continuous_conj.measurable.comp (hf.comp hu.measurable)).mul hf
    refine (integrable_const (C*C)).mono' hy.aestronglyMeasurable (.of_forall fun ω => ?_)
    simp only [Y,norm_mul,RCLike.norm_conj]
    exact mul_le_mul (hC _) (hC _) (norm_nonneg _) ((norm_nonneg _).trans (hC ω))
  have hr : MemLp (fun ω => (F ω).re) 2 (normalizedLaw Q).toMeasure :=
    MemLp.of_bound (Complex.measurable_re.comp hf).aestronglyMeasurable C
      (.of_forall fun ω => (Complex.abs_re_le_norm _).trans (hC ω))
  have hj : MemLp (fun ω => (F ω).im) 2 (normalizedLaw Q).toMeasure :=
    MemLp.of_bound (Complex.measurable_im.comp hf).aestronglyMeasurable C
      (.of_forall fun ω => (Complex.abs_im_le_norm _).trans (hC ω))
  refine (add_nonneg (real_part v hν hS hp hQ _ (Complex.measurable_re.comp hF) hr)
    (real_part v hν hS hp hQ _ (Complex.measurable_im.comp hF) hj)).trans_eq ?_
  have h₁ := (hr.comp_measurePreserving hu).integrable_mul hr
  have h₂ := (hj.comp_measurePreserving hu).integrable_mul hj
  refine Eq.trans ?_ (integral_re hi)
  refine (integral_add h₁ h₂).symm.trans ?_
  refine integral_congr_ae (.of_forall fun ω => ?_)
  change _ = (Y ω).re
  simp [Y,Complex.mul_re,Pi.mul_apply,Function.comp_apply]

end Spherical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining
end
