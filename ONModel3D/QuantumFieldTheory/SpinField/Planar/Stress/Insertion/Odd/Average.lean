module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Odd.Test
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Odd.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Endpoint.Radial
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Axis

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Filter MeasureTheory
open scoped Topology ContDiff InnerProductSpace

namespace Insertion.Radial.Mirror

/-! Conditional representatives of balanced magnetic words can be
chosen to preserve both internal signs at the original pointwise cost. -/
open NonGaussian Fixed Fixed.Construction
open Fixed.Construction.Displacement.Odd
open Fixed.Construction.Displacement.Report

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {X Y : Observable} {r L : ℕ}
    {B M q : ℝ}

open Fixed.Construction.Visible
open Displacement
open StatisticalMechanics.PhaseDiagram (rotateConfig)

variable {F : Observable} {A : ℝ}

private theorem turn_integral (hν : IsFreeBoundaryState betaChi ν) (j : Fin 2)
    (hX : IsBoundedObservable X) :
    (∫ σ, X (Report.Projection.turn j σ) ∂ν.toMeasure) = ∫ σ, X σ ∂ν.toMeasure := by
  have hp := (Threshold.reflected hν).2.1 (Fold.reflect j)
  have hi := integral_map hp.aemeasurable hX.1.aestronglyMeasurable
  rw [hp.map_eq] at hi
  exact hi.symm

private theorem turn_swap (hν : IsFreeBoundaryState betaChi ν) (j : Fin 2)
    (hX : IsBoundedObservable X) (hY : IsBoundedObservable Y) :
    (∫ σ, X (Report.Projection.turn j σ) * Y σ ∂ν.toMeasure) =
      ∫ σ, X σ * Y (Report.Projection.turn j σ) ∂ν.toMeasure := by
  have he := turn_integral hν j (hX.mul (Report.Projection.rotate_bounded j hY))
  change (∫ σ, X (Report.Projection.turn j σ) * Y (Report.Projection.turn j
    (Report.Projection.turn j σ)) ∂ν.toMeasure) = _ at he
  simp only [Report.Projection.turn_sq] at he
  exact he

private theorem turn_bound (j : Fin 2) (hF : ∀ σ, |F σ| ≤ A) :
    ∀ σ, |Fold.average j F σ| ≤ A := by
  intro σ
  change |(1/2:ℝ) * (F σ + F (Report.Projection.turn j σ))| ≤ _
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
  have he := (abs_add_le (F σ) (F (Report.Projection.turn j σ))).trans
    (add_le_add (hF _) (hF _))
  linarith only [he]

theorem average_represents (hν : IsFreeBoundaryState betaChi ν) (j : Fin 2)
    (h : Endpoint.Represents ν (box r : Set Site) F X A)
    (he : ∀ σ, X (Report.Projection.turn j σ) = X σ) :
    Endpoint.Represents ν (box r : Set Site) (Fold.average j F) X A := by
  refine ⟨continuous_const.smul (h.continuous.add
      (h.continuous.comp (rotateConfig (Fold.reflect j)).continuous)),
    Report.Projection.average_support j h.support,turn_bound j h.bound,
    h.original,h.localize,?_⟩
  intro Y hY hs
  have hf : IsBoundedObservable F := .of_continuous h.continuous
  have hY' := Report.Projection.rotate_bounded j hY
  have hs' : DependsOn (Y ∘ Report.Projection.turn j) (box r : Set Site)ᶜ := by
    intro σ τ hστ
    exact hs (fun x hx => congrArg (StatisticalMechanics.PhaseDiagram.rotatePoint _) (hστ x hx))
  have he' := turn_swap hν j h.original hY
  simp only [he] at he'
  have hp := h.equal _ hY' hs'
  change (∫ σ, F σ * Y (Report.Projection.turn j σ) ∂ν.toMeasure) =
    ∫ σ, X σ * Y (Report.Projection.turn j σ) ∂ν.toMeasure at hp
  change (∫ σ, ((1/2:ℝ) * (F σ + F (Report.Projection.turn j σ))) * Y σ ∂ν.toMeasure) = _
  simp only [mul_assoc, add_mul]
  have hi : Integrable (fun σ => F (Report.Projection.turn j σ) * Y σ) ν.toMeasure :=
    ((Report.Projection.rotate_bounded j hf).mul hY).integrable _
  rw [integral_const_mul, integral_add ((hf.mul hY).integrable _) hi, turn_swap hν j hf hY,
    h.equal Y hY hs, hp, ← he']
  ring

theorem balanced_inner {a : Word} (ha : Balanced a.label)
    (z : Spacing → Spacing) (p : ℕ+) (j : Fin 2) (σ : SpinConfiguration 2) :
    Endpoint.inner z p a (Report.Projection.turn j σ) = Endpoint.inner z p a σ := by
  unfold Endpoint.inner Endpoint.raw
  refine congrArg (_ * ·) ?_
  have he k :
      (Report.Projection.turn j σ (Endpoint.centers p a.point k)).val (a.label k) =
      (if a.label k = j then (-1:ℝ) else 1) *
        (σ (Endpoint.centers p a.point k)).val (a.label k) := by
    rw [Report.Projection.turn_apply]
    split <;> simp
  simp only [he, Finset.prod_mul_distrib,ha j,one_mul]

theorem balanced_representative (hν : IsFreeBoundaryState betaChi ν)
    {z : Spacing → Spacing} {p : ℕ+} {a : Word} (ha : Balanced a.label)
    (h : Endpoint.Represents ν (box r : Set Site) F (Endpoint.inner z p a) A) :
    ∃ U, Endpoint.Represents ν (box r : Set Site) U (Endpoint.inner z p a) A ∧
      Signs r U := by
  have hr := average_represents hν 1 (average_represents hν 0 h (balanced_inner ha z p 0))
    (balanced_inner ha z p 1)
  exact ⟨_,hr,.of_continuous hr.continuous,hr.support,Report.Projection.both_internal F⟩

end Insertion.Radial.Mirror

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
