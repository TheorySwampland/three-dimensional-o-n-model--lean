module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Magnetic.Mirror.Strong

/-!
# Magnetic generation of every known positive word

The number of tensor labels decreases strictly, while a split can
increase the number of magnetic labels.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap
open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction Construction.ContactGrid
open Construction.Response (mesh mesh_val mesh_vanishing)
open scoped Topology ContDiff
namespace Tower.Charge.Magnetic.Mirror

open scoped RealInnerProductSpace

variable {ι : Type} {ρ : ℝ} {σ : Fin 2 → ι} {τ : Fin 3 × Fin 3 → ι}
    {H : PointSource.Collection ι}

open Insertion.Radial (Index color dir)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ b t : ℝ}
    {m k : ℕ} {x : Point 2} {y : Config 2 m} {s : Fin 3 × Fin 3}

namespace Basis

variable (g : Geometry H σ τ ρ) (hk : Known H σ τ (Multiple.kernel ν z Δ b))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)

def stage (g : Geometry H σ τ ρ) (N : ℕ) : Prop :=
  ∀ {m : ℕ} (l : Fin m → Tag) {y : Config 2 m} (hy : Above ρ y),
    ok σ τ l → count l < N → g.point (word σ τ l hy) ∈ g.magnetic.topologicalClosure

include hk hν hS h ht in
theorem front {N : ℕ} (ih : stage g N) (l : Fin (m+1) → Tag) {u : Config 2 (m+1)}
    (hu : Above ρ u) (hl : ok σ τ l) (hc : count l < N+1) (hs : l 0 = .inr s) :
    g.point (word σ τ l hu) ∈ g.magnetic.topologicalClosure := by
  obtain ⟨a,l,rfl⟩ := Fin.exists_cons l
  obtain ⟨x,y,rfl⟩ := Fin.exists_cons u
  rw [Fin.cons_zero] at hs
  subst a
  rw [count_cons] at hc
  refine g.magnetic.isClosed_topologicalClosure.mem_of_tendsto
    (strong g hk hl hν hS h ht hu) ?_
  filter_upwards [ready hu] with t hr
  rw [vector_eq _ _ _ _ _ hr]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
    (ih (opened l i) (hr i) (hl.opened i) (by rw [count_opened]; omega))

include hk hν hS h ht in
theorem all_stages (N : ℕ) : stage g N := by
  induction N with
  | zero =>
    intro m l y hy hl hc
    exact (Nat.not_lt_zero _ hc).elim
  | succ N ih =>
    intro m l y hy hl hc
    by_cases hp : ∀ i, ∃ a, l i = .inl a
    · exact pure_mem g l hy hp
    push Not at hp
    obtain ⟨i,hi⟩ := hp
    cases m with
    | zero => exact Fin.elim0 i
    | succ m =>
      obtain ⟨s,hs⟩ : ∃ s, l i = .inr s := by
        cases he : l i with
        | inl a => exact (hi a he).elim
        | inr s => exact ⟨s,rfl⟩
      let e := Equiv.swap (0 : Fin (m+1)) i
      refine permuted_mem hk g l hy e
        (front g hk hν hS h ht ih _ _ (fun j => hl (e j)) ?_ (s := s) ?_)
      · have he : count (l ∘ e) = count l :=
          Equiv.sum_comp e (fun i => cost (l i))
        exact he.trans_lt hc
      · simpa only [Function.comp_apply,e,Equiv.swap_apply_left] using hs

include hk hν hS h ht in
theorem generated : g.generated := by
  intro p
  obtain ⟨l,hp,hl,he⟩ := represent p
  rw [← he]
  exact all_stages g hk hν hS h ht (count l + 1) l hp hl (Nat.lt_succ_self _)

end Basis

end Tower.Charge.Magnetic.Mirror
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap
end
