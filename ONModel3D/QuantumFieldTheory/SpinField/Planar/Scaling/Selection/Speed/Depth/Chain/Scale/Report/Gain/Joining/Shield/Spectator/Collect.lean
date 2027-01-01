module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Stream

/-! Use the same limiting function to read all assignments in a finite alphabet and all test functions requested in the magnetic record. -/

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

theorem Stream.collect (g : Stream ν S z a O B C m) (hS : IsRawField S)
    (ht : Tendsto (fun i => law ν S z (a i)) atTop (𝓝 μ))
    (Y : ι → Field 2 → ℝ) (hm : ∀ i, Measurable[info O] (Y i)) (hb : ∀ i ω, |Y i ω| ≤ 1) :
    ∃ v : X → Field 2 → ℝ, (∀ x, Satisfies g μ x (v x)) ∧
      ∀ i, Measurable fun x => ∫ ω, Y i ω * v x ω ∂μ.toMeasure := by
  refine select_record (fun n x (V : Sight O) => response ν S z a (g.test x) V.val n)
    (Satisfies g μ) g.measured ?_ (g.realize hS ht) ?_ Y hm hb
  · intro x V
    refine ⟨B x,fun n => ?_⟩
    have hh := (g.regular x n).mul (bounded_project hS z (a n) V.property.1)
    rw [response]
    refine abs_integral_le_integral_abs.trans ?_
    have hh' := integral_mono (hh.integrable ν).abs
      (integrable_const (μ := ν.toMeasure) (B x)) (fun σ => by
        change |g.test x n σ * project S z (a n) V.val σ| ≤ B x
        rw [abs_mul]
        exact (mul_le_of_le_one_right (abs_nonneg _) (V.property.2 _)).trans (g.bound x n σ))
    simpa only [Pi.mul_apply,integral_const,probReal_univ,one_smul] using hh'
  intro x v hv
  exact MemLp.of_bound hv.1.aestronglyMeasurable (B x)
    (.of_forall fun ω => (Real.norm_eq_abs _).trans_le (hv.2.1 ω))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator
end
