module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Single.Model
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Single.Divergence
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Conservation.Reflection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Single.Polar

/-! Smoothness and local conservation of the single-stress kernel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation Filter MeasureTheory
open scoped Topology ContDiff InnerProductSpace

namespace WardFlux.Single

open QFTInfra.CFT Insertion.Radial
open Critical.Interaction hiding radius

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ B t : ℝ}

open Scaling NonGaussian QFTInfra.Field.CorrelationFunction

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {Z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
  {W : JointDistribution 2 (Fin 2)} {K₀ : Kernel 2}
open Shear.Single

variable {n : ℕ}

theorem model_smooth (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S Z μ M W K₀ Δ) (B : ℝ) :
    Conservation.Smooth (ordered K₀ Δ B) := by
  intro m l w hw
  change Function.Injective w at hw
  have hs {k : ℕ} (p : Fin k → Fin 2) (y : Config 2 k) (hy : Function.Injective y) :
      ContDiffAt ℝ ∞ (ordered K₀ Δ B k (.inl ∘ p)) y := by
    rw [show ordered K₀ Δ B k (.inl ∘ p) = K₀ k p from ordered_spin _ _ _ _ _]
    exact (h.analytic k p y hy).contDiffAt
  cases m with
  | zero =>
    have he : l = .inl ∘ (fun _ => (0:Fin 2)) := funext fun i => Fin.elim0 i
    rw [he]
    exact (hs _ w hw).contDiffWithinAt
  | succ m =>
    rcases placement l with ⟨p,rfl⟩ | ⟨A,p,rfl⟩ | ⟨b,A,hl⟩
    · exact (hs _ w hw).contDiffWithinAt
    · have hi : Function.Injective (Fin.cons (w 0) (Fin.tail w)) := by
        rw [Fin.cons_self_tail]
        exact hw
      have hm : ContDiff ℝ ∞ (fun z : Config 2 (m+1) => (z 0, Fin.tail z)) :=
        (contDiff_apply ℝ _ _).prodMk (contDiff_pi.mpr fun j => contDiff_apply ℝ _ j.succ)
      rw [show ordered K₀ Δ B (m+1) (Fin.cons (.inr A) (.inl ∘ p)) =
          (fun z => value K₀ Δ B p (Fin.tail z) A (z 0)) from funext (model_head _ _ _ _ _)]
      exact ((Shear.single_smooth hν hS h _ B p (p := (w 0,Fin.tail w)) hi).comp w
        (f := fun z => (z 0, Fin.tail z)) hm.contDiffAt).contDiffWithinAt
    · rw [show ordered K₀ Δ B (m+1) l = (fun _ => 0) from
        funext (fun z => ordered_tail K₀ Δ B z hl)]
      exact contDiffWithinAt_const

private theorem update_zero {V : Type} (f : Fin (n+1) → V) (v : V) :
    Function.update f 0 v = Fin.cons v (Fin.tail f) := by
  funext j
  cases j using Fin.cases <;> simp [Fin.tail]

theorem model_conserved (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S Z μ M W K₀ Δ) (hv : Conserved K₀ Δ B) :
    (ordered K₀ Δ B).IsConservedTraceless := by
  intro m l w hw i
  obtain ⟨hl,hs,ht⟩ := polarized hν hS h B m l w hw i
  refine ⟨hl,hs,ht,?_⟩
  cases m with
  | zero => exact Fin.elim0 i
  | succ m =>
    cases i using Fin.cases with
    | succ i =>
      have he (A : Tensor) (p : Config 2 (m+1)) :
          ordered K₀ Δ B (m+1) (Function.update l i.succ (.inr A)) p = 0 :=
        ordered_tail K₀ Δ B p (j := i) (D := A) (Function.update_self _ _ _)
      simp [he]
    | zero =>
      rcases cases_label (Fin.tail l) with ⟨p,hp⟩ | ⟨b,A,hb⟩
      · have hi : Function.Injective (Fin.cons (w 0) (Fin.tail w)) := by
          rw [Fin.cons_self_tail]
          exact hw
        simp only [update_zero, hp, model_pair]
        exact hv p hi
      · have he (D : Tensor) (p : Config 2 (m+1)) :
            ordered K₀ Δ B (m+1) (Function.update l 0 (.inr D)) p = 0 := by
          apply ordered_tail _ _ _ _ (j := b) (D := A)
          rw [Function.update_of_ne b.succ_ne_zero]
          exact hb
        simp [he]

end WardFlux.Single

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
