module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Free.Cluster.Remote
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Free.Cluster.Pole
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Free.Separation

/-!
# The far puncture estimate for the original joint word

Place the escaping spin at the front. All remaining letters stay in
one bounded region with distinct limits, so the centered group estimate
applies to the genuine joint correlation.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Free.Reading

open Filter MeasureTheory
open Critical NonGaussian Scaling QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction Construction.ContactGrid
open Construction.Response (mesh mesh_vanishing)
open Tier (Space basis)
open scoped Topology InnerProductSpace ContDiff

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
    {n : ℕ → ℕ} {m k : ℕ} {ι E : Type} {ρ : E → ι} {σ : Fin 2 → ι}
    {Y : ι → PointSource n} {H : PointSource.Collection ι} {l : Fin m → Fin 2}
    {x y : E} {a : Fin m → Space} {Δ : ℝ}
    {S : LatticeFamily} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2}

open Motion

theorem far (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (hn : Tendsto n atTop atTop) (hH : PointSource.Joint ν Y H)
    (hσ : ∀ c, (Y (σ c)).X = (PointSource.spin z n c).X)
    (hx : (Y (ρ x)).Degree 3) (hy : (Y (ρ y)).Degree 3) (l : Fin m → Fin 2)
    (ha : Motion.Admissible (basis 2) a) (hg : Motion.Generic (basis 2) a) :
    ∀ i, ∃ A : ℝ, 0 < A ∧ ∀ᶠ t in 𝓝[≠] (-(basis 2)-a i),
      |correl H ρ σ l x y (original (basis 2) a t)| ≤
        A * dist (fromChart (basis 2) (a i+t)) (basis 2) ^ (-(Δ+1/2)) := by
  cases m with
  | zero => exact fun i => i.elim0
  | succ m =>
    intro i
    let b := labels ρ σ (l ∘ Cluster.skip i) x y
    have hb (j) : ∃ p, (Y (b j)).Degree p := by
      cases j using Fin.cases with
      | zero => exact ⟨3,hx⟩
      | succ j =>
        cases j using Fin.cases with
        | zero => exact ⟨3,hy⟩
        | succ j =>
          obtain ⟨C,hC,hspin⟩ := PointSource.spin_power hν hS h ht
          refine ⟨Δ,?_⟩
          change (Y (σ (l (Cluster.skip i j)))).Degree Δ
          rw [PointSource.Degree, hσ]
          exact (hspin hn _ 1).degree hC one_pos
    have hm := Cluster.remaining_limit ha hg i
    have hi : Function.Injective
        (Cluster.remaining (basis 2) a i (-(basis 2)-a i)) :=
      injective_motion (Cluster.others ha hg i)
    obtain ⟨A,hA,hu⟩ := Cluster.far_word hν hS h ht hn hH hσ hb hm hi
      (g := fun t => original (basis 2) a t i) (Cluster.far_limit (basis 2) a i) (l i)
    refine ⟨A,hA,?_⟩
    filter_upwards [hu, Cluster.admissible_near ha (-(basis 2)-a i)] with t hu' ht'
    have hf := hH.permute hn (labels ρ σ l x y) (injective_motion ht') (Cluster.front i)
    unfold labels place at hf
    rw [Cluster.front_order, Cluster.front_order] at hf
    unfold correl original labels place
    rw [← hf]
    exact hu'

theorem endBounds (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (hn : Tendsto n atTop atTop) (hH : PointSource.Joint ν Y H)
    (hσ : ∀ c, (Y (σ c)).X = (PointSource.spin z n c).X)
    (hx : (Y (ρ x)).Degree 3) (hy : (Y (ρ y)).Degree 3) (l : Fin m → Fin 2)
    (ha : Motion.Admissible (basis 2) a) (hg : Motion.Generic (basis 2) a) :
    EndBounds (basis 2) Δ (correl H ρ σ l x y) a :=
  ⟨near hν hS h ht hn hH hσ hx hy l ha hg, far hν hS h ht hn hH hσ hx hy l ha hg⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Free.Reading
end
