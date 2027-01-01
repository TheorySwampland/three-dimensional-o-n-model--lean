module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cross.Restriction

/-! Finite private kernels with possibly vanishing entries. Restriction to the side of a cut always retains their total mass. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Random

open Finset WordJet
open Magnetic.Word.Cross (Push Reads)
open scoped Classical

variable {Ω Ξ B I J : Type} [Fintype Ω] [Fintype Ξ] [Fintype I] [Fintype J]
    {q : Ω → ℝ} {r : Ξ → ℝ} {b : Ω → B} {σ : Ω → Ω → Ω} {δ : ℝ}

structure Kernel (Ω I : Type) [Fintype I] where
  mass : Ω → I → ℝ
  nonneg : ∀ x i, 0 ≤ mass x i
  one : ∀ x, ∑ i, mass x i = 1

namespace Kernel

def pair (F : Kernel Ω I) (G : Kernel Ω J) : Kernel Ω (I × J) where
  mass x a := F.mass x a.1 * G.mass x a.2
  nonneg x a := mul_nonneg (F.nonneg ..) (G.nonneg ..)
  one x := by simp only [Fintype.sum_prod_type,← mul_sum,G.one,mul_one,F.one]

omit [Fintype Ω] [Fintype Ξ] in
theorem lift [Nonempty Ω] (F : Kernel Ω I) {a : Ω → Ξ} (h : Reads a F.mass) :
    ∃ G : Kernel Ξ I, F.mass = G.mass ∘ a := by
  let g := fun y => if he : ∃ x, a x = y then he.choose else Classical.arbitrary Ω
  refine ⟨⟨F.mass ∘ g,fun y => F.nonneg (g y),fun y => F.one (g y)⟩,?_⟩
  funext x
  have he : ∃ y, a y = a x := ⟨x,rfl⟩
  simp only [Function.comp_apply,g,dite_eq_left he]
  exact h _ _ he.choose_spec.symm

def along (F : Kernel Ω I) (u : Ξ → Ω) : Kernel Ξ I :=
  ⟨F.mass ∘ u,fun x => F.nonneg (u x),fun x => F.one (u x)⟩

def law (F : Kernel Ω I) (q : Ω → ℝ) (x : Ω × I) := q x.1 * F.mass x.1 x.2

omit [Fintype Ω] in
theorem positive (F : Kernel Ω I) (hq : ∀ x, 0 ≤ q x) (x : Ω × I) :
    0 ≤ F.law q x := mul_nonneg (hq _) (F.nonneg ..)

theorem first (F : Kernel Ω I) (q : Ω → ℝ) : Push (F.law q) q Prod.fst := by
  intro f
  rw [Fintype.sum_prod_type]
  simp only [law,← sum_mul,← mul_sum,F.one,mul_one]

theorem push {F : Kernel Ω I} {G : Kernel Ξ I} {a : Ω → Ξ}
    (h : Push q r a) (he : F.mass = G.mass ∘ a) :
    Push (F.law q) (G.law r) (Prod.map a id) := by
  intro f
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
  have hs := h (fun y => ∑ i, G.mass y i * f (y,i))
  simpa only [law,he,Prod.map_apply,id_eq,Function.comp_apply,mul_sum,mul_assoc] using hs

end Kernel

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Random
end
