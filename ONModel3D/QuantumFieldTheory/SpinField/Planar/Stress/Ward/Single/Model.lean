module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Single.Weak
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Compact.Shear
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Single.Head

/-! A kernel for identities with the unique stress placed in the first
slot. Only purely magnetic words and a single stress at the head are read. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation Filter MeasureTheory
open scoped Topology ContDiff InnerProductSpace

namespace WardFlux.Single

open QFTInfra.CFT Insertion.Radial
open Critical.Interaction hiding radius

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ B t : ℝ}

variable {n : ℕ} {x : Point 2} {y : Config 2 n} {A D : Tensor} {K₀ : Kernel 2}

def value (K₀ : Kernel 2) (Δ B : ℝ) (l : Fin n → Fin 2) (y : Config 2 n)
    (A : Tensor) (x : Point 2) : ℝ :=
  Shear.single K₀ Δ B (Splitting.symmetricPart A) l (x,y)

theorem value_eq (K₀ : Kernel 2) (Δ B : ℝ) (l : Fin n → Fin 2) (y : Config 2 n)
    (hA : A.IsSymm) (x : Point 2) :
    value K₀ Δ B l y A x = Shear.single K₀ Δ B A l (x,y) := by
  rw [value, Shear.Single.symm_part hA]

open Shear.Single (ordered ordered_head ordered_spin ordered_tail cases_label)

theorem model_head (K₀ : Kernel 2) (Δ B : ℝ) (l : Fin n → Fin 2)
    (A : Tensor) (w : Config 2 (n+1)) :
    ordered K₀ Δ B (n+1) (Fin.cons (.inr A) (.inl ∘ l)) w =
      value K₀ Δ B l (Fin.tail w) A (w 0) := by
  have he := ordered_head K₀ Δ B A (.inl ∘ l) (w 0) (Fin.tail w)
  rw [Fin.cons_self_tail] at he
  exact he

theorem model_pair (K₀ : Kernel 2) (Δ B : ℝ) (l : Fin n → Fin 2)
    (A : Tensor) (x : Point 2) (y : Config 2 n) :
    ordered K₀ Δ B (n+1) (Fin.cons (.inr A) (.inl ∘ l)) (Fin.cons x y) =
      value K₀ Δ B l y A x := by
  rw [model_head, Fin.tail_cons, Fin.cons_zero]

theorem placement (l : Fin (n+1) → Fin 2 ⊕ Tensor) :
    (∃ p : Fin (n+1) → Fin 2, l = .inl ∘ p) ∨
    (∃ (A : Tensor) (p : Fin n → Fin 2), l = Fin.cons (.inr A) (.inl ∘ p)) ∨
      ∃ (b : Fin n) (A : Tensor), l b.succ = .inr A := by
  rcases cases_label (Fin.tail l) with ⟨p,hp⟩ | ⟨b,A,hb⟩
  · have he := (Fin.cons_self_tail l).symm
    rw [hp] at he
    cases h : l 0 with
    | inl i =>
      rw [h] at he
      exact Or.inl ⟨Fin.cons i p, by rw [Fin.comp_cons]; exact he⟩
    | inr A =>
      rw [h] at he
      exact Or.inr (Or.inl ⟨A,p,he⟩)
  exact Or.inr (Or.inr ⟨b,A,hb⟩)

open Scaling NonGaussian QFTInfra.Field.CorrelationFunction

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {Z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
  {W : JointDistribution 2 (Fin 2)}

theorem value_smooth (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S Z μ M W K₀ Δ)
    (B : ℝ) (l : Fin n → Fin 2) (hd : Function.Injective (Fin.cons x y)) (A : Tensor) :
    ContDiffAt ℝ ∞ (value K₀ Δ B l y A) x :=
  (Shear.single_smooth hν hS h _ B l (p := (x,y)) hd).comp x
    (f := fun z => (z,y)) (contDiffAt_id.prodMk contDiffAt_const)

end WardFlux.Single

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
