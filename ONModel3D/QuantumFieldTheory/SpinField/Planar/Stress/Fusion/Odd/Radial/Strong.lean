module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Odd.Radial

/-! # Strong form of the leading odd-channel limit -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Odd

open Critical Scaling NonGaussian Filter MeasureTheory
open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Insertion.Radial
open scoped Topology InnerProductSpace

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ t : ℝ}
    {G : ScalarStressKernel 2 (Fin 2)}

namespace Layer


theorem remainder_limit (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (a : Word) (c : Fin 2 → ℝ) (d : Fin 2 → Word)
    (h : ∀ b : Word, Tendsto (fun s => ⟪vector G Δ b,
      normalized G Δ s (remainder G Δ a c d)⟫_ℝ) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun s => normalized G Δ s (remainder G Δ a c d)) (𝓝[>] 0) (𝓝 0) := by
  apply strong_zero hc hb
  have hu := tendsto_finsetSum Finset.univ (fun i _ => (h (d i)).const_mul (c i))
  have ht := (h a).sub hu
  simp only [mul_zero,Finset.sum_const_zero,sub_zero] at ht
  simpa only [remainder,inner_sub_left,sum_inner,real_inner_smul_left] using ht

end Layer

/-- For each odd word the leading coefficients are independent of the
chosen interior point used to represent the single magnetic legs. -/
theorem Leading.strong (hf : Leading K Δ) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (a : Word) (ha : _root_.Odd a.length) :
    ∃ c : Fin 2 → ℝ, ∀ (x : Point 2) (hx : x ≠ 0) (hx' : radius x < 1),
      Tendsto (fun s => Layer.normalized (magneticExtension K) Δ s
        (Layer.remainder (magneticExtension K) Δ a c (Layer.one x hx hx')))
        (𝓝[>] 0) (𝓝 0) := by
  have hc := magneticExtension_conformal hν hS h
  have hb := boundedOrbit hν hS h
    (fun m l x _ => congrFun (magneticExtension_spin K m l) x) hc
  obtain ⟨c,hc'⟩ := hf a.length a.label a.point ha
    (Fin.cons_injective_iff.mpr ⟨fun ⟨i,e⟩ => a.nonzero i e,a.distinct⟩)
  refine ⟨c,fun x hx hx' => Layer.remainder_limit hc hb a c (Layer.one x hx hx') ?_⟩
  intro b
  exact Layer.subtract hc hb h.analytic a c x hx hx' b
    (hc' _ b.label b.outer (Layer.centered_outer b))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Odd
end
