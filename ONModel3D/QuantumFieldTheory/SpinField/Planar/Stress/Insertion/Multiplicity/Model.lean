module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Multiplicity.Weak
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Multiplicity.Measure
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Single.Model
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Single.Head

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Filter MeasureTheory
open scoped Topology ContDiff InnerProductSpace

namespace Insertion.Radial.Mirror

/-! An ordered one-slot kernel for a general radial spin-two family.
It is zero unless the first slot is a stress and the remaining ones
are magnetic. -/

open Stress.Visible.Spin
open WardFlux

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ : ℝ} {V : Family (Space G Δ)}
    {T W : Family (Primary G Δ 3)} {a b i j : Fin 3}

open scoped Classical

variable {n : ℕ} {x : Point 2} {y : Config 2 n}

section
variable {E : Type*} [AddCommGroup E] [Module ℝ E]

def polarize (V : Family E) (A : Tensor) : E :=
  ∑ i, ∑ j, A i j • V i j

theorem polarize_single (V : Family E) (a b : Fin 3) :
    polarize V (Matrix.single a b 1) = V a b := by
  simp [polarize,Matrix.single_apply,ite_smul,ite_and]

theorem polarize_linear (V : Family E) : IsLinearMap ℝ (polarize V) where
  map_add A B := by simp [polarize,add_smul,Finset.sum_add_distrib]
  map_smul r A := by simp [polarize,mul_smul,Finset.smul_sum]

theorem polarize_symm {V : Family E} (h : ∀ i j, V i j = V j i) (A : Tensor) :
    polarize V A.transpose = polarize V A := by
  rw [polarize,Finset.sum_comm,polarize]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ =>
    congrArg (A j i • ·) (h i j)

theorem polarize_trace {V : Family E} (h : ∑ i, V i i = 0) :
    polarize V 1 = 0 := by
  simpa [polarize,Matrix.one_apply,ite_smul] using h

end

def active (G : ScalarStressKernel 2 (Fin 2)) (Δ : ℝ)
    (V : Family (Space G Δ)) : ScalarStressKernel 2 (Fin 2)
  | 0, _, _ => 0
  | m+1, l, y => match l 0 with
    | .inl _ => 0
    | .inr A => if ∀ i : Fin m, (l i.succ).isLeft then
        evaluate G Δ ((Sum.elim id fun _ => 0) ∘ Fin.tail l) (y 0) (Fin.tail y)
          (polarize V A) else 0

theorem active_head (V : Family (Space G Δ)) (A : Tensor)
    (l : Fin n → Fin 2) (p : Config 2 (n+1)) :
    active G Δ V (n+1) (Fin.cons (.inr A) (.inl ∘ l)) p =
      evaluate G Δ l (p 0) (Fin.tail p) (polarize V A) := by
  simp [active,Function.comp_def]

theorem active_cons (V : Family (Space G Δ)) (A : Tensor) (l : Fin n → Fin 2)
    (x : Point 2) (y : Config 2 n) :
    active G Δ V (n+1) (Fin.cons (.inr A) (.inl ∘ l)) (Fin.cons x y) =
      evaluate G Δ l x y (polarize V A) := by
  rw [active_head, Fin.cons_zero, Fin.tail_cons]

theorem active_single (V : Family (Space G Δ)) (a b : Fin 3) (l : Fin n → Fin 2)
    (x : Point 2) (y : Config 2 n) :
    active G Δ V (n+1) (Fin.cons (.inr (Matrix.single a b 1)) (.inl ∘ l))
      (Fin.cons x y) = evaluate G Δ l x y (V a b) := by
  rw [active_cons,polarize_single]

theorem active_tail (V : Family (Space G Δ)) {l : Fin (n+1) → Fin 2 ⊕ Tensor}
    {i : Fin n} {A : Tensor} (hl : l i.succ = .inr A) (p : Config 2 (n+1)) :
    active G Δ V (n+1) l p = 0 := by
  have h : ¬∀ j : Fin n, (l j.succ).isLeft := fun hf => by simpa [hl] using hf i
  rw [active]
  cases l 0 <;> simp [h]

theorem values_symmetric (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (hT : Covariant (angles hc hb 3) T) (i j : Fin 3) : values T i j = values T j i :=
  congrArg Subtype.val (hT.symmetric i j)

theorem values_trace (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (hT : Covariant (angles hc hb 3) T) : ∑ i, values T i i = 0 := by
  have hh := congrArg Subtype.val hT.traceless
  rw [Submodule.coe_sum,Submodule.coe_zero] at hh
  exact hh

end Insertion.Radial.Mirror

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
