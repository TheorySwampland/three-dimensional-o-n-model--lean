module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Report.Sample

/-! Both sides of the measured covariance have the correct prior
mean, even when the second physical point is translated on the lattice. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Report

open Critical NonGaussian MeasureTheory Filter QFTInfra.Foundation Stress
open Stress.Fixed.Construction Stress.Fixed.Construction.Mesh
open Stress.Fixed.Construction.Response.Root (Weight)
open Stress.Shear.Net.Law Stress.Fixed
open Stress.Shear.Net.Law.Limit (Data integral_of_preserving)
open QFTInfra.Lattice.MaximalCorrelation renaming translate → shiftSpin

variable {I : Type} [Fintype I] {ν : Grid.Law} {μ : FieldLaw 2}
    {z : Spacing → Spacing} {T : Bool → Grid.Table I} {U : Bool → Table I} {e : Spacing}
    {u : Response.Test} {v : Bool → Site} {ρ : ProbabilityMeasure (Data (Bool × I))}
    {c B : ℝ}

theorem spin_mean (hν : IsFreeBoundaryState betaChi ν)
    (h : MeasurePreserving (spin T z e u v) ν.toMeasure ρ.toMeasure)
    (hc : 0 < c) (hB : 1 ≤ B) (hp : ∀ k, Posterior.Controlled ρ c B (fun x => x k))
    (b : Bool) (M : ℝ) (w : Weight I) :
    (∫ x, root ρ (branch b) (T b) M w x ∂ρ.toMeasure) =
      ∫ σ, Response.Root.root ν M w (T b) σ ∂ν.toMeasure := by
  have h' := h.comp ((Threshold.reflected hν).1.stationary (-(v b)))
  rw [integral_of_preserving h' (root_measurable ρ b (T b) M w)]
  apply integral_congr_ae
  refine Eventually.of_forall fun σ => ?_
  have he : shiftSpin (v b) (shiftSpin (-(v b)) σ) = σ := by
    funext y
    simp only [shiftSpin,← add_assoc,neg_add_cancel,zero_add]
  simp only [Function.comp_apply,spin_root hν h hc hB hp]
  exact congrArg (Response.Root.root ν M w (T b)) he

def discrete (ν : Grid.Law) (T : Bool → Grid.Table I) (M : ℝ)
    (w : Bool → Weight I) (v : Bool → Site) :=
  let F (b : Bool) := Grid.centered ν (Response.Root.root ν M (w b) (T b))
  ∫ σ, F false (shiftSpin (v false) σ) * F true (shiftSpin (v true) σ) ∂ν.toMeasure

def continuum (μ : FieldLaw 2) (U : Bool → Table I) (M : ℝ) (w : Bool → Weight I) :=
  let F (b : Bool) := (U b).rootRead μ M (w b)
  ∫ ω, (F false ω - ∫ τ, F false τ ∂μ.toMeasure) *
    (F true ω - ∫ τ, F true τ ∂μ.toMeasure) ∂μ.toMeasure

theorem spin_covariance (hν : IsFreeBoundaryState betaChi ν)
    (h : MeasurePreserving (spin T z e u v) ν.toMeasure ρ.toMeasure)
    (hc : 0 < c) (hB : 1 ≤ B) (hp : ∀ k, Posterior.Controlled ρ c B (fun x => x k))
    (M : ℝ) (w : Bool → Weight I) :
    covariance ρ (branch false) (branch true) (T false) (T true) M (w false) (w true) =
      discrete ν T M w v := by
  let X (b : Bool) := root ρ (branch b) (T b) M (w b)
  have hm (b) : Measurable (X b) := root_measurable ..
  refine (integral_of_preserving h (F := fun x =>
    (X false x - ∫ y, X false y ∂ρ.toMeasure) * (X true x - ∫ y, X true y ∂ρ.toMeasure))
    (((hm false).sub measurable_const).mul ((hm true).sub measurable_const))).trans ?_
  simp only [X,spin_mean hν h hc hB hp,spin_root hν h hc hB hp,discrete,Grid.centered]

theorem ordinary_covariance (h : MeasurePreserving (ordinary U u) μ.toMeasure ρ.toMeasure)
    (M : ℝ) (w : Bool → Weight I) :
    covariance ρ (branch false) (branch true) (U false).layout (U true).layout M
      (w false) (w true) = continuum μ U M w := by
  let X (b : Bool) := root ρ (branch b) (U b).layout M (w b)
  have hm (b) : Measurable (X b) := root_measurable ..
  refine (integral_of_preserving h (F := fun x =>
    (X false x - ∫ y, X false y ∂ρ.toMeasure) * (X true x - ∫ y, X true y ∂ρ.toMeasure))
    (((hm false).sub measurable_const).mul ((hm true).sub measurable_const))).trans ?_
  rw [integral_of_preserving h (hm false),integral_of_preserving h (hm true)]
  simp only [X,ordinary_root h,continuum]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Report
end
