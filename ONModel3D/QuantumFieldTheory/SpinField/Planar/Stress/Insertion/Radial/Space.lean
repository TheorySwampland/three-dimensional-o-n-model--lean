module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Positive
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Geometry
open Filter MeasureTheory
open scoped Topology ContDiff InnerProductSpace

namespace Insertion.Radial


/-! Real Hilbert space of point configurations in a punctured unit ball.
The scalar product below is the spherical one coming from the time reflection. -/

open UniformSpace

variable {m n : ℕ}

/-- The open domain of point words for the radial pairing. -/
def Good (x : Config 2 n) : Prop :=
  Function.Injective x ∧ (∀ i, x i ≠ 0) ∧ (∀ i, radius (x i) < 1)

def Good.word {x : Config 2 n} (h : Good x) (l : Fin n → Fin 2) : Word :=
  ⟨n, l, x, h.1, h.2.1, h.2.2⟩

theorem Word.good (a : Word) : Good a.point := ⟨a.distinct, a.nonzero, a.inside⟩

variable (G : ScalarStressKernel 2 (Fin 2)) (Δ : ℝ)

/-- Use zero outside the conformal domain to parameterize the space by
the kernel and its scaling dimension, independently of proofs. -/
def kernel (a b : Word) : ℝ := by
  classical
  exact if G.IsConformal (fun _ => Δ) then pairing G Δ a b else 0

theorem kernel_symm (a b : Word) : kernel G Δ a b = kernel G Δ b a := by
  unfold kernel
  split
  · exact pairing_symm ‹_› a b
  · rfl


def form (f g : Word →₀ ℝ) : ℝ :=
  f.sum fun a c => g.sum fun b d => c * d * kernel G Δ a b

theorem form_nonneg (f : Word →₀ ℝ) : 0 ≤ form G Δ f f := by
  by_cases hc : G.IsConformal (fun _ => Δ)
  · have he := pairing_nonneg hc (fun a : f.support => a.val) (fun a => f a.val)
    simpa only [form, kernel, ite_eq_left hc, Finsupp.sum,
      ← Finset.sum_attach f.support, Finset.univ_eq_attach] using he
  · simp [form, kernel, hc]

/-- Algebraic span of the point words. -/
def Span (_G : ScalarStressKernel 2 (Fin 2)) (_Δ : ℝ) := Word →₀ ℝ

instance : AddCommGroup (Span G Δ) := inferInstanceAs (AddCommGroup (Word →₀ ℝ))
instance : Module ℝ (Span G Δ) := inferInstanceAs (Module ℝ (Word →₀ ℝ))

def wrap : (Word →₀ ℝ) ≃ₗ[ℝ] Span G Δ where
  toFun f := f
  invFun f := f
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

instance preInner : PreInnerProductSpace.Core ℝ (Span G Δ) where
  inner f g := form G Δ ((wrap G Δ).symm f) ((wrap G Δ).symm g)
  conj_inner_symm f g := by
    unfold form
    rw [Finsupp.sum_comm]
    simp only [starRingEnd_apply, star_trivial]
    refine Finsupp.sum_congr fun a _ => Finsupp.sum_congr fun b _ => ?_
    rw [kernel_symm]
    ring
  re_inner_nonneg f := form_nonneg G Δ _
  add_left f g h := by
    rw [map_add]
    unfold form
    rw [Finsupp.sum_add_index'] <;> simp [add_mul, Finsupp.sum_add]
  smul_left f g c := by
    rw [map_smul]
    unfold form
    rw [Finsupp.sum_smul_index] <;> simp [Finsupp.mul_sum, ← mul_assoc]

instance : SeminormedAddCommGroup (Span G Δ) :=
  InnerProductSpace.Core.toSeminormedAddCommGroup (𝕜 := ℝ)

instance : InnerProductSpace ℝ (Span G Δ) := InnerProductSpace.ofCore (preInner G Δ)

/-- Completion also factors out the null space of the positive form. -/
abbrev Space := Completion (Span G Δ)

def lift : (Word →₀ ℝ) →ₗ[ℝ] Space G Δ :=
  (Completion.toComplL (S := ℝ)).toLinearMap.comp (wrap G Δ).toLinearMap

def vector (a : Word) : Space G Δ := lift G Δ (.single a 1)

def state (l : Fin n → Fin 2) (x : Config 2 n) : Space G Δ := by
  classical
  exact if hx : Good x then vector G Δ (hx.word l) else 0

theorem inner_lift (f g : Word →₀ ℝ) :
    ⟪lift G Δ f, lift G Δ g⟫_ℝ = form G Δ f g :=
  Completion.inner_coe (wrap G Δ f) (wrap G Δ g)

variable {G Δ}

theorem inner_vector (hc : G.IsConformal (fun _ => Δ)) (a b : Word) :
    ⟪vector G Δ a, vector G Δ b⟫_ℝ = pairing G Δ a b := by
  rw [vector, vector, inner_lift, form]
  simp [Finsupp.sum_single_index, kernel, hc]

theorem inner_state (hc : G.IsConformal (fun _ => Δ)) (l : Fin n → Fin 2)
    {x : Config 2 n} (hx : Good x) (r : Fin m → Fin 2) {y : Config 2 m} (hy : Good y) :
    ⟪state G Δ l x, state G Δ r y⟫_ℝ = pairing G Δ (hx.word l) (hy.word r) := by
  rw [state, state, dite_eq_left hx, dite_eq_left hy, inner_vector hc]

end Insertion.Radial

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
