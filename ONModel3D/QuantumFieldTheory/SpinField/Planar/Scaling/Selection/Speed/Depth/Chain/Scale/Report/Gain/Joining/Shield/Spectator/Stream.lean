module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Borel

/-! A measurable sequence of bounded multipliers determines both field bounds and its total integral on every refinement. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator

open Filter MeasureTheory
open scoped Topology Classical
variable {X : Type} [MeasurableSpace X]

open QFTInfra.Foundation (Point)
open Recovery.Strong.Magnetic (info)
open Zoom (views dense_clip cylinder_view)
variable {O : Set (Point 2)} {μ : FieldLaw 2}
    {ι : Type} [Countable ι] [Nonempty ι]

open Critical StatisticalMechanics NonGaussian
open Stress.Fixed (Observable IsBoundedObservable)
open Zoom (response project bounded_project Guard CylinderBound)
variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {a : ℕ → Spacing} {B C m : X → ℝ}

structure Stream (ν : ProbabilityMeasure (SpinConfiguration 2)) (S : LatticeFamily)
    (z : Spacing → Spacing) (a : ℕ → Spacing) (O : Set (Point 2)) (B C m : X → ℝ) where
  test : X → ℕ → Observable
  regular : ∀ x j, IsBoundedObservable (test x j)
  measured : ∀ j (Y : Sight O), Measurable fun x => response ν S z a (test x) Y.val j
  positive : ∀ x, 0 ≤ B x
  bound : ∀ x j σ, |test x j σ| ≤ B x
  high : ∀ x, ∀ᶠ j in atTop, ∀ Y : Sight O, |response ν S z a (test x) Y.val j| ≤ C x
  total : ∀ x, Tendsto (fun j => ∫ σ, test x j σ ∂ν.toMeasure) atTop (𝓝 (m x))

variable (g : Stream ν S z a O B C m)

def Satisfies (g : Stream ν S z a O B C m) (μ : FieldLaw 2) (x : X) (v : Field 2 → ℝ) :=
  Measurable v ∧ (∀ ω, |v ω| ≤ B x) ∧ CylinderBound μ O v (C x) ∧
    (∫ ω, v ω ∂μ.toMeasure) = m x ∧
    ∃ U : Ultrafilter ℕ, (U : Filter ℕ) ≤ atTop ∧
      ∀ Y ∈ views O, Tendsto (response ν S z a (g.test x) Y) (U : Filter ℕ)
        (𝓝 (∫ ω, Y ω * v ω ∂μ.toMeasure))

theorem Stream.guarded (hS : IsRawField S) (x : X) :
    Guard ν S z a (g.test x) O (B x) := by
  intro Y hY
  refine Eventually.of_forall fun j => ?_
  have hb := bounded_project hS z (a j) hY
  rw [response,← integral_const_mul]
  refine abs_integral_le_integral_abs.trans (integral_mono
    (((g.regular x j).mul hb).integrable ν).abs ((hb.integrable ν).abs.const_mul _) fun σ => ?_)
  change |g.test x j σ * project S z (a j) Y σ| ≤ _
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (g.bound x j σ) (abs_nonneg _)

theorem Stream.realize (hS : IsRawField S)
    (ht : Tendsto (fun i => law ν S z (a i)) atTop (𝓝 μ)) (x : X)
    (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop) :
    ∃ v, Satisfies g μ x v ∧ ∀ Y : Sight O, Tendsto (response ν S z a (g.test x) Y.val)
      (U : Filter ℕ) (𝓝 (∫ ω, Y.val ω * v ω ∂μ.toMeasure)) := by
  obtain ⟨v,hm,hb,he,hc⟩ := Guard.paired hS ht hU (g.regular x) (g.guarded hS x) (g.positive x)
    (fun Y hY hy _ hε => (g.high x).mono fun _ hj =>
      (hj ⟨Y,cylinder_view hY,hy⟩).trans (le_add_of_nonneg_right hε.le))
  refine ⟨v,⟨hm,hb,hc,?_,U,hU,he⟩,fun Y => he Y.val Y.property.1⟩
  have hu := he _ (clear O).property.1
  change Tendsto (fun i => ∫ σ, g.test x i σ * 1 ∂ν.toMeasure) (U : Filter ℕ)
    (𝓝 (∫ ω, 1 * v ω ∂μ.toMeasure)) at hu
  simp only [mul_one,one_mul] at hu
  exact tendsto_nhds_unique hu ((g.total x).mono_left hU)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator
end
