module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Compact.Active.Suffix
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Compact.Active.Positive
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Compact.Active.Regular

/-!
# Compact contraction after exterior special conformal derivatives

An arbitrary magnetic prefix is held fixed during differentiation.
All positions can vary over the compact set during passage to the limit.
The active tensor has a single positive width throughout each test.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Compact

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction Construction.ContactGrid
open Construction.Response (mesh mesh_val mesh_vanishing)
open scoped Topology ContDiff

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
    {G : ScalarStressKernel 2 (Fin 2)} {c : Part} {n : ℕ → ℕ} {Z : Local c n}
    {m : ℕ} {Δ B t p : ℝ} {A : Tensor} {l : Fin m → Fin 2}
    {x : Point 2} {y : Config 2 m}
variable {S : LatticeFamily} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2}

open Active

variable {k : ℕ}

theorem active_actions (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (hn : Tendsto n atTop atTop) (hd : Z.Degree p) (hG : Z.Profile ν z G)
    (hA : A.IsSymm) (B : ℝ) (l : Fin (k+m) → Fin 2) (ds : List (Point 2))
    {L : Set (Point 2 × Config 2 k × Config 2 m)} (hL : IsCompact L)
    (hi : ∀ q ∈ L, Function.Injective (withCenter (Fin.cons q.1 (Fin.append q.2.1 q.2.2)))) :
    TendstoUniformlyOn (fun t q => Visitor.actions Δ ds
      (fun y => split G c Δ B 1 ![A] ![q.1] ![t] (k+m) l (Fin.append q.2.1 y)) q.2.2)
      (fun q => Visitor.actions Δ ds
        (fun y => active G c Δ B A l q.1 (Fin.append q.2.1 y)) q.2.2)
      (𝓝[>] (0 : ℝ)) L := by
  have hv := (identified hν hS h ht hn hd hG hA B l).analytic
  have hu : TendstoUniformlyOn (fun t => output Δ ds (Active.finite G c Δ B A l t))
      (output Δ ds (value G c Δ B A l)) (𝓝[>] (0 : ℝ)) L := by
    refine uniform_of_moving hL (fun q hq => output_continuousAt (hv _ (hi q hq)) Δ ds) ?_
    intro s w v hs hv' hw
    have hd' : Active.join v ∈ domain (k+m) := hi v hv'
    have hw' := (continuous_join.tendsto v).comp hw
    refine output_tendsto (U := fun j => Active.finite G c Δ B A l (s j)) (hv _ hd')
      ?_ hw ?_ Δ ds
    · exact (clear_moving hs hd' hw').mono fun _ hc => finite_analytic hG Δ B A l hc
    exact fun I => moving hν hS h ht hn hd hG hA B l I hs hd' hw'
  simpa only [output, suffix, Active.finite, value, Fin.cons_zero, Fin.tail_cons] using! hu

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Compact
end
