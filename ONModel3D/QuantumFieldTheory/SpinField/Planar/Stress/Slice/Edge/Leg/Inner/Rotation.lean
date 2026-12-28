module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Slice.Edge.Leg.Inner.Chart
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Magnetic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Kernel

/-! # Moving the distinguished magnetic label to the cluster origin -/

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

theorem spacing_right : Tendsto (fun a : Spacing => a.val) atBot (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.mpr ⟨tendsto_spacing_zero, .of_forall fun a => a.property⟩

def liftPerm (e : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n+1)) where
  toFun := Fin.cases 0 fun i => (e i).succ
  invFun := Fin.cases 0 fun i => (e.symm i).succ
  left_inv k := by cases k using Fin.cases <;> simp
  right_inv k := by cases k using Fin.cases <;> simp

theorem cons_perm {α : Type} (e : Equiv.Perm (Fin n)) (x : α) (y : Fin n → α) :
    (Fin.cons x y : Fin (n+1) → α) ∘ liftPerm e = Fin.cons x (y ∘ e) := by
  funext k
  cases k using Fin.cases <;> simp [liftPerm]

theorem kernel_perm (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (l : Fin n → Fin 2) (x : Config 2 n) (e : Equiv.Perm (Fin n))
    (hx : Function.Injective (x ∘ e)) : K n l x = K n (l ∘ e) (x ∘ e) := by
  have hi := hx.of_comp_right e.surjective
  have he := Insertion.Radial.reindex (magneticExtension_conformal hν hS h) l hi e
  simpa only [Insertion.Radial.spin, magneticExtension_spin] using! he.symm

def place (Q : Tensor) (p x : Point 2) : Point 2 := Q.mulVec x + p

def localPoint (Q : Tensor) (p x : Point 2) : Point 2 := Q.transpose.mulVec (x - p)

theorem place_local {Q : Tensor} (hQ : Q.transpose * Q = 1) (p x : Point 2) :
    place Q p (localPoint Q p x) = x := by
  rw [place, localPoint, Matrix.mulVec_mulVec, mul_eq_one_comm.mp hQ,
    Matrix.one_mulVec, sub_add_cancel]

theorem place_injective {Q : Tensor} (hQ : Q.transpose * Q = 1) (p : Point 2) :
    Function.Injective (place Q p) := by
  apply Function.LeftInverse.injective (g := localPoint Q p)
  intro x
  rw [localPoint, place, add_sub_cancel_right, Matrix.mulVec_mulVec, hQ, Matrix.one_mulVec]

theorem place_kernel (hk : Conformal K Δ) {Q : Tensor} (hQ : Q.transpose * Q = 1)
    (p : Point 2) (l : Fin n → Fin 2) {y : Config 2 n} (hy : Function.Injective y) :
    K n l (place Q p ∘ y) = K n l y := by
  simpa only [place, Function.comp_def, one_smul, Real.one_rpow, one_mul] using
    (hk n l y hy).1 Q p 1 hQ one_pos


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.ContactGrid.Slice.Leg.Inner
end
