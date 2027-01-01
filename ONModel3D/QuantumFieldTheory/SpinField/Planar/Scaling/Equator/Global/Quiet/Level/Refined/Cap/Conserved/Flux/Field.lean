module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Flux.Kernel

/-! The two free indices give a smooth, conserved, traceless kernel without imposing any transformation law for a spin-two representation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Flux

open Critical QFTInfra.Foundation QFTInfra.CFT Filter MeasureTheory
open Stress (magneticExtension Tensor wardPartial wardPartial_apply)
open Stress.Geometry
open Stress.Insertion.Radial
open Stress.Insertion.Radial.Mirror (has_scale flow_outer polarize polarize_single)
open Stress.Multiple.Expansion (outerState)
open Stress.Visible.Spin (Family)
open Stress.WardFlux
open scoped Topology ContDiff RealInnerProductSpace

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ d r t s : ℝ} {n : ℕ}
    {x : Point 2} {y : Config 2 n} {v : Space G Δ} {V : Family (Space G Δ)}
    {a b i j : Fin 3}
variable (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)

open Stress.Insertion.Radial.Mirror (polarize_linear polarize_symm polarize_trace)
variable (h : Slice G Δ d V)
include h

theorem Slice.kernel_smooth (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ) :
    Stress.Conservation.Smooth (kernel G Δ d V) := by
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
      rw [show kernel G Δ d V (m+1) (Fin.cons (.inr A) (.inl ∘ p)) =
          (fun z => read G Δ d p (z 0) (Fin.tail z) (polarize V A))
            from funext (kernel_head _ _ _)]
      exact ((smooth hc hb (h.polarized A) p
        (p := (w 0,Fin.tail w)) hi).comp w (f := fun z => (z 0, Fin.tail z))
          hm.contDiffAt).contDiffWithinAt
    · rw [show kernel G Δ d V (m+1) l = (fun _ => 0) from
        funext (kernel_tail _ hl)]
      exact contDiffWithinAt_const

omit h in
private theorem update_zero {E : Type} (f : Fin (n+1) → E) (v : E) :
    Function.update f 0 v = Fin.cons v (Fin.tail f) := by
  funext j
  cases j using Fin.cases <;> simp [Fin.tail]

theorem Slice.kernel_conserved (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ) :
    (kernel G Δ d V).IsConservedTraceless := by
  intro m l w hw i
  cases m with
  | zero => exact Fin.elim0 i
  | succ m =>
    cases i using Fin.cases with
    | succ i =>
      have he (A : Tensor) (p : Config 2 (m+1)) :
          kernel G Δ d V (m+1) (Function.update l i.succ (.inr A)) p = 0 :=
        kernel_tail _ (i := i) (A := A) (Function.update_self _ _ _) p
      simp [he]
      exact ⟨by simp,by simp⟩
    | zero =>
      rcases Stress.Shear.Single.cases_label (Fin.tail l) with ⟨p,hp⟩ | ⟨b,A,hb'⟩
      · have hi : Function.Injective (Fin.cons (w 0) (Fin.tail w)) := by
          rw [Fin.cons_self_tail]
          exact hw
        simp only [update_zero,hp,kernel_cons]
        refine ⟨⟨?_,?_⟩,?_,?_,?_⟩
        · intro A B
          rw [(polarize_linear _).map_add,map_add]
        · intro a A
          rw [(polarize_linear _).map_smul,map_smul]
        · intro A
          rw [polarize_symm (h.symmetric)]
        · rw [polarize_trace (h.trace),map_zero]
        · intro j
          change (∑ a : Fin 3, fderiv ℝ (fun t => read G Δ d p t (Fin.tail w)
            (polarize V (Matrix.single a j 1))) (w 0) (axis a)) = 0
          simp only [polarize_single]
          exact h.divergence hc hb p hi j
      · have he (D : Tensor) (p : Config 2 (m+1)) :
            kernel G Δ d V (m+1) (Function.update l 0 (.inr D)) p = 0 := by
          apply kernel_tail _ (i := b) (A := A)
          rw [Function.update_of_ne b.succ_ne_zero]
          exact hb'
        simp [he]
        exact ⟨by simp,by simp⟩

theorem Slice.kernel_fields (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ) :
    Single.Fields (kernel G Δ d V) :=
  ⟨h.kernel_smooth hc hb,h.kernel_conserved hc hb⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Flux
end
