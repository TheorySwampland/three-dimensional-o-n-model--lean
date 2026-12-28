module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Slice.Edge.Leg.Inner.Rotation

/-! # Transport of the two endpoint kernel and its spectator permutation -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.ContactGrid.Slice.Leg.Inner

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.Field.CorrelationFunction
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ p : ℝ}
variable {n : ℕ} {B d R : ℝ} {f : Fin n → SpinTest 2} {A : Point 2 → Tensor}

variable {Q : Tensor} {y : Config 2 n} {u v : Point 2}

theorem placed (hQ : Q.transpose * Q = 1) (e : Equiv.Perm (Fin n))
    (p : Point 2) (y : Config 2 n) :
    place Q p ∘ (localPoint Q p ∘ (y ∘ e)) = y ∘ e := by
  funext i
  exact place_local hQ p _

theorem local_injective (hQ : Q.transpose * Q = 1) (e : Equiv.Perm (Fin n))
    (p : Point 2) (hy : Function.Injective y) :
    Function.Injective (localPoint Q p ∘ (y ∘ e)) := by
  exact (Function.LeftInverse.injective (show Function.LeftInverse (place Q p) (localPoint Q p)
    from place_local hQ p)).comp (hy.comp e.injective)

theorem transport (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (hQ : Q.transpose * Q = 1) (e : Equiv.Perm (Fin n)) (p : Point 2) (l : Fin n → Fin 2)
    (hy : Function.Injective (localPoint Q p ∘ (y ∘ e))) :
    K n (l ∘ e) (localPoint Q p ∘ (y ∘ e)) = K n l y := by
  have hx := (place_injective hQ p).comp hy
  rw [placed hQ] at hx
  erw [← place_kernel h.primary hQ p (l ∘ e) hy, placed hQ]
  exact (kernel_perm hν hS h l y e hx).symm

theorem transport_pair (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (hQ : Q.transpose * Q = 1) (e : Equiv.Perm (Fin n)) (p : Point 2) (l : Fin n → Fin 2)
    (i : Fin 2) (hy : Function.Injective
      (Fin.cons u (Fin.cons v (localPoint Q p ∘ (y ∘ e))))) :
    K (n+2) (Fin.cons i (Fin.cons i l))
      (Fin.cons (place Q p u) (Fin.cons (place Q p v) y)) =
    K (n+2) (Fin.cons i (Fin.cons i (l ∘ e)))
      (Fin.cons u (Fin.cons v (localPoint Q p ∘ (y ∘ e)))) := by
  let X : Config 2 (n+2) := Fin.cons (place Q p u) (Fin.cons (place Q p v) y)
  have he : X ∘ liftPerm (liftPerm e) =
      place Q p ∘ Fin.cons u (Fin.cons v (localPoint Q p ∘ (y ∘ e))) := by
    simp only [X, cons_perm, Fin.comp_cons, placed hQ]
  have hx := (place_injective hQ p).comp hy
  rw [← he] at hx
  refine (kernel_perm hν hS h (Fin.cons i (Fin.cons i l)) X _ hx).trans ?_
  erw [he, cons_perm, cons_perm]
  exact place_kernel h.primary hQ p _ hy


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.ContactGrid.Slice.Leg.Inner
end
