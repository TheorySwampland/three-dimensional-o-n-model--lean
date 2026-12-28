module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Single.Head
import Mathlib.Topology.UniformSpace.UniformApproximation

/-! Local continuity of a single insertion follows from compact
convergence and regularity of the magnetic kernel at any fixed,
sufficiently small positive split. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open scoped Topology

open MeasureTheory Scaling NonGaussian QFTInfra.Field.CorrelationFunction
open Filter Matrix Stress.Geometry Stress.Inversion ScalarStressKernel
open Splitting (symmetricPart symmetricPart_symm)

namespace Shear.Single

variable {K : Kernel 2} {Δ B : ℝ} {n : ℕ} {x : Point 2} {y : Config 2 n}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)}

variable {l : Fin n → Fin 2} {p : Point 2 × Config 2 n}

theorem split_continuousAt (hc : (magneticExtension K).IsConformal (fun _ => Δ))
    (A : Tensor) (B : ℝ) (l : Fin n → Fin 2)
    (hp : Function.Injective (Fin.cons p.1 p.2)) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ContinuousAt (fun q : Point 2 × Config 2 n =>
      splitStress (magneticExtension K) Δ B t A q.1 (.inl ∘ l) q.2) p := by
  filter_upwards [Splitting.eventually_injective hp] with t ht
  simp only [ContinuousAt, splitStress]
  refine tendsto_const_nhds.mul (tendsto_finsetSum _ fun k _ =>
    tendsto_finsetSum _ fun s _ => tendsto_const_nhds.mul
      (tendsto_finsetSum _ fun i _ => ?_))
  have hd := (hc.smooth (n+2)
    (Fin.cons (.inl i) (Fin.cons (.inl i) (.inl ∘ l)))).continuousOn.continuousAt
      ((Fixed.Construction.isOpen_injective_config _).mem_nhds (ht k s))
  have he : Continuous (fun q : Point 2 × Config 2 n =>
      (Fin.cons (q.1 + t • faceDirection k s) (Fin.cons (q.1 - t • faceDirection k s) q.2) :
        Config 2 (n+2))) :=
    (continuous_fst.add continuous_const).finCons (A := fun _ : Fin (n+2) => Point 2)
      ((continuous_fst.sub continuous_const).finCons (A := fun _ : Fin (n+1) => Point 2)
        continuous_snd)
  exact hd.tendsto.comp (he.tendsto p)

variable (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)

include hν hS h

theorem continuousAt_single (A : Tensor) (B : ℝ) (l : Fin n → Fin 2)
    (hp : Function.Injective (Fin.cons p.1 p.2)) : ContinuousAt (single K Δ B A l) p := by
  have hc : Continuous (fun q : Point 2 × Config 2 n => (Fin.cons q.1 q.2 : Config 2 (n+1))) :=
    continuous_fst.finCons (A := fun _ : Fin (n+1) => Point 2) continuous_snd
  obtain ⟨L,hL,hm,hd⟩ := exists_compact_subset
    ((Fixed.Construction.isOpen_injective_config _).preimage hc) (x := p) hp
  have hu := uniform_single_of_scaling hν hS h A B l hL (fun _ hq => hd hq)
  refine continuousAt_of_locally_uniform_approx_of_continuousAt fun u hU => ?_
  obtain ⟨t,ht,he⟩ := ((split_continuousAt (magneticExtension_conformal hν hS h) A B l hp).and
    (hu u hU)).exists
  exact ⟨L,mem_interior_iff_mem_nhds.mp hm,_,ht,he⟩

theorem head_continuous (l : Fin n → Fin 2 ⊕ Tensor) (A : Tensor) (B : ℝ)
    (hp : Function.Injective (Fin.cons p.1 p.2)) :
    ContinuousAt (fun q : Point 2 × Config 2 n => head K Δ B l q.1 q.2 A) p := by
  rcases cases_label l with ⟨v,rfl⟩ | ⟨i,D,hi⟩
  · exact continuousAt_single hν hS h _ B v hp
  · simp only [head_zero K Δ B A _ _ _ hi]
    exact continuousAt_const

theorem regular (B : ℝ) : Inversion.Regular (ordered K Δ B) := by
  intro m l
  have hc := magneticExtension_conformal hν hS h
  cases m with
  | zero => exact (hc.smooth 0 l).continuousOn
  | succ m =>
    intro y hy
    cases he : l 0 with
    | inl j =>
      have hu : ordered K Δ B (m+1) l = magneticExtension K (m+1) l := by
        funext v
        rw [ordered, he]
      rw [hu]
      exact (hc.smooth _ l).continuousOn _ hy
    | inr A =>
      have hu : ordered K Δ B (m+1) l =
          (fun q : Point 2 × Config 2 m => head K Δ B (Fin.tail l) q.1 q.2 A) ∘
            (fun z : Config 2 (m+1) => (z 0, Fin.tail z)) := by
        funext v
        rw [ordered, he]
        rfl
      have hz : Continuous (fun z : Config 2 (m+1) => (z 0, Fin.tail z)) :=
        (continuous_apply _).prodMk (continuous_pi fun i => continuous_apply i.succ)
      have hx : Function.Injective (Fin.cons (y 0) (Fin.tail y)) := by
        rw [Fin.cons_self_tail]
        exact hy
      rw [hu]
      exact ((head_continuous hν hS h (Fin.tail l) A B (p := (y 0, Fin.tail y)) hx).comp
        (f := fun z : Config 2 (m+1) => (z 0, Fin.tail z)) hz.continuousAt).continuousWithinAt

end Shear.Single

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
