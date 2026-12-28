module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Multiplicity.Model
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Multiplicity.Smooth
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Multiplicity.Rigid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Single.Field

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Filter MeasureTheory
open scoped Topology ContDiff InnerProductSpace

namespace Insertion.Radial.Mirror

/-! Smoothness and stress conservation for the ordered radial kernel. -/

open Stress.Visible.Spin
open WardFlux

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ : ℝ} {V : Family (Space G Δ)}
    {T W : Family (Primary G Δ 3)} {a b i j : Fin 3}

variable {n : ℕ} {x : Point 2} {y : Config 2 n}

private theorem polarize_primary (T : Family (Primary G Δ 3)) (A : Tensor) :
    polarize (values T) A ∈ Primary G Δ 3 := by
  unfold polarize
  exact Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ =>
    Submodule.smul_mem _ _ (T i j).property

theorem active_smooth (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (T : Family (Primary G Δ 3)) :
    Conservation.Smooth (active G Δ (values T)) := by
  intro m l w hw
  change Function.Injective w at hw
  cases m with
  | zero => exact contDiffWithinAt_const
  | succ m =>
    rcases Single.placement l with ⟨p,rfl⟩ | ⟨A,p,rfl⟩ | ⟨b,A,hl⟩
    · exact contDiffWithinAt_const
    · have hi : Function.Injective (Fin.cons (w 0) (Fin.tail w)) := by
        rw [Fin.cons_self_tail]
        exact hw
      have hm : ContDiff ℝ ∞ (fun z : Config 2 (m+1) => (z 0, Fin.tail z)) :=
        (contDiff_apply ℝ _ _).prodMk (contDiff_pi.mpr fun j => contDiff_apply ℝ _ j.succ)
      rw [show active G Δ (values T) (m+1) (Fin.cons (.inr A) (.inl ∘ p)) =
          (fun z => evaluate G Δ p (z 0) (Fin.tail z) (polarize (values T) A))
            from funext (active_head _ _ _)]
      exact ((evaluate_smooth hc hb (polarize_primary T A).1 p
        (p := (w 0,Fin.tail w)) hi).comp w (f := fun z => (z 0, Fin.tail z))
          hm.contDiffAt).contDiffWithinAt
    · rw [show active G Δ (values T) (m+1) l = (fun _ => 0) from
        funext (active_tail _ hl)]
      exact contDiffWithinAt_const

private theorem update_zero {E : Type} (f : Fin (n+1) → E) (v : E) :
    Function.update f 0 v = Fin.cons v (Fin.tail f) := by
  funext j
  cases j using Fin.cases <;> simp [Fin.tail]

theorem active_conserved (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (hT : Covariant (angles hc hb 3) T) :
    (active G Δ (values T)).IsConservedTraceless := by
  intro m l w hw i
  cases m with
  | zero => exact Fin.elim0 i
  | succ m =>
    cases i using Fin.cases with
    | succ i =>
      have he (A : Tensor) (p : Config 2 (m+1)) :
          active G Δ (values T) (m+1) (Function.update l i.succ (.inr A)) p = 0 :=
        active_tail _ (i := i) (A := A) (Function.update_self _ _ _) p
      simp [he]
      exact ⟨by simp,by simp⟩
    | zero =>
      rcases Shear.Single.cases_label (Fin.tail l) with ⟨p,hp⟩ | ⟨b,A,hb'⟩
      · have hi : Function.Injective (Fin.cons (w 0) (Fin.tail w)) := by
          rw [Fin.cons_self_tail]
          exact hw
        simp only [update_zero,hp,active_cons]
        refine ⟨⟨?_,?_⟩,?_,?_,?_⟩
        · intro A B
          rw [(polarize_linear _).map_add,map_add]
        · intro a A
          rw [(polarize_linear _).map_smul,map_smul]
        · intro A
          rw [polarize_symm (values_symmetric hc hb hT)]
        · rw [polarize_trace (values_trace hc hb hT),map_zero]
        · intro j
          change (∑ a : Fin 3, fderiv ℝ (fun t => evaluate G Δ p t (Fin.tail w)
            (polarize (values T) (Matrix.single a j 1))) (w 0) (axis a)) = 0
          simp only [polarize_single]
          exact evaluate_divergence hc hb hT p hi j
      · have he (D : Tensor) (p : Config 2 (m+1)) :
            active G Δ (values T) (m+1) (Function.update l 0 (.inr D)) p = 0 := by
          apply active_tail _ (i := b) (A := A)
          rw [Function.update_of_ne b.succ_ne_zero]
          exact hb'
        simp [he]
        exact ⟨by simp,by simp⟩

theorem active_fields (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (hT : Covariant (angles hc hb 3) T) :
    Single.Fields (active G Δ (values T)) :=
  ⟨active_smooth hc hb T,active_conserved hc hb hT⟩

end Insertion.Radial.Mirror

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
