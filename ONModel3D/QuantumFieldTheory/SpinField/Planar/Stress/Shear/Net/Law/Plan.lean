module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law.Layer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law.Measurable
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law.Separable

/-! The rooted continuum measurement is a genuine Bochner integral
of ordinary, centred local magnetic vectors. The scalar intensity
contains the density of roots per unit volume. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law

open Critical Scaling Scaling.Collision Scaling.FirstZero MeasureTheory Filter
open scoped Topology InnerProductSpace
open QFTInfra.Foundation Fixed.Construction Fixed.Construction.Mesh
open Fixed.Construction.Response.Root (Weight)
open Fixed.Construction.Posterior

variable {I A : Type} [Fintype I] [MeasurableSpace A]

def reading (μ : FieldLaw 2) (T : Table I) (M : ℝ) (w : Weight I) : Space μ :=
  center (lift μ (T.rootRead μ M w))

def plan (μ : FieldLaw 2) (P : Measure A) (D : A → Table I)
    (M intensity : ℝ) (w : A → Weight I) : Space μ :=
  intensity • ∫ a, reading μ (D a) M (w a) ∂P

structure ValidPlan (μ : FieldLaw 2) (D : A → Table I) (x : Point 2)
    (r c B M L : ℝ) (w : A → Weight I) : Prop where
  measurable : MeasurablePlan M D
  weights : MeasurableWeight w
  valid : ∀ a, (D a).Valid μ c B
  supported : ∀ a, (D a).Supported x r
  scale : 0 ≤ M
  limit : 0 ≤ L
  bounded : ∀ a, Response.Root.Bounded (D a).layout M L (w a)

variable {μ : FieldLaw 2} {D : A → Table I} {x : Point 2} {r c B M L : ℝ}
    {w : A → Weight I}

namespace ValidPlan

theorem realizes (h : ValidPlan μ D x r c B M L w) (hm : RegularLaw μ) (a : A) :
    Realizes μ x r (2 * layerCost I c B M L) ((D a).rootRead μ M (w a)) :=
  (h.valid a).realizes_root hm (h.supported a) h.scale h.limit (h.bounded a)

theorem reading_ae (h : ValidPlan μ D x r c B M L w) (hm : RegularLaw μ) (a : A) :
    ∀ᵐ ω ∂μ.toMeasure, reading μ (D a) M (w a) ω =
      (D a).rootRead μ M (w a) ω - ∫ τ, (D a).rootRead μ M (w a) τ ∂μ.toMeasure := by
  have he := (h.realizes hm a).properties.1
  filter_upwards [he, center_ae (lift μ ((D a).rootRead μ M (w a)))] with ω hω hy
  rw [reading,hy,hω,integral_congr_ae he]

theorem strong (h : ValidPlan μ D x r c B M L w) (hm : RegularLaw μ) :
    StronglyMeasurable (fun a => reading μ (D a) M (w a)) :=
  strong_of_joint (h.measurable.centered h.weights μ) (h.reading_ae hm)

theorem average_bound (h : ValidPlan μ D x r c B M L w) (hm : RegularLaw μ)
    (P : Measure A) [IsProbabilityMeasure P] :
    let Y := fun a => reading μ (D a) M (w a)
    Integrable Y P ∧ (∫ a, Y a ∂P) ∈ localSpace μ x r ∧
      ‖∫ a, Y a ∂P‖ ≤ 2 * layerCost I c B M L := by
  exact average (h.strong hm).aestronglyMeasurable
    (Eventually.of_forall fun a => center_mem (h.realizes hm a).properties.2.1)
    (Eventually.of_forall fun a => (center_norm _).trans (h.realizes hm a).properties.2.2)

theorem local_plan (h : ValidPlan μ D x r c B M L w) (hm : RegularLaw μ)
    (P : Measure A) [IsProbabilityMeasure P] (t : ℝ) :
    plan μ P D M t w ∈ localSpace μ x r ∧
      ‖plan μ P D M t w‖ ≤ |t| * (2 * layerCost I c B M L) := by
  obtain ⟨_,hy,hb⟩ := h.average_bound hm P
  refine ⟨(localSpace μ x r).smul_mem t hy, ?_⟩
  rw [plan,norm_smul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left hb (abs_nonneg _)

theorem inner_plan (h : ValidPlan μ D x r c B M L w) (hm : RegularLaw μ)
    (P : Measure A) [IsProbabilityMeasure P] (t : ℝ) (Z : Space μ) :
    ⟪plan μ P D M t w,Z⟫_ℝ = t * ∫ a, ⟪reading μ (D a) M (w a),Z⟫_ℝ ∂P := by
  rw [plan, real_inner_smul_left, real_inner_comm, ← integral_inner (h.average_bound hm P).1]
  exact congrArg (t * ·) (integral_congr_ae (Eventually.of_forall fun _ => real_inner_comm _ _))

theorem centered (h : ValidPlan μ D x r c B M L w) (hm : RegularLaw μ)
    (P : Measure A) [IsProbabilityMeasure P] (t : ℝ) :
    ⟪constant μ,plan μ P D M t w⟫_ℝ = 0 := by
  rw [real_inner_comm,h.inner_plan hm]
  have he (a : A) : ⟪reading μ (D a) M (w a),constant μ⟫_ℝ = 0 := by
    rw [real_inner_comm,inner_constant,reading,center_zero]
  simp only [he,integral_zero,mul_zero]

theorem pair (h : ValidPlan μ D x r c B M L w) (hm : RegularLaw μ)
    (P : Measure A) [IsProbabilityMeasure P] (t : ℝ) (Z : Space μ) :
    ⟪plan μ P D M t w,Z⟫_ℝ = t * ∫ a, ∫ ω,
      ((D a).rootRead μ M (w a) ω - ∫ τ, (D a).rootRead μ M (w a) τ ∂μ.toMeasure) *
        Z ω ∂μ.toMeasure ∂P := by
  rw [h.inner_plan hm]
  refine congrArg (t * ·) (integral_congr_ae (Eventually.of_forall fun a => ?_))
  dsimp only
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [h.reading_ae hm a] with ω he
  rw [Real.inner_apply,he]

end ValidPlan

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law
end
