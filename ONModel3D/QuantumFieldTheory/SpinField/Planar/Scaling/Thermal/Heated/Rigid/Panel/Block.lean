module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Label
public import Mathlib.Algebra.Order.BigOperators.Expect

/-! Uniform averages of products of independent dipoles. We keep the
two lists of labels separate so they can be permuted independently. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Panel

open Finset StatisticalMechanics.PhaseDiagram XY
open scoped BigOperators

variable {α I : Type} {k : ℕ}

abbrev Block (α : Type) (k : ℕ) := (Fin k → α) × (Fin k → α)

def atom (f : α → I) (d : α × α) : Charge I := evaluation (f d.1) / evaluation (f d.2)

def word (f : α → I) (b : Block α k) : Charge I :=
  Exterior.signal (f ∘ b.1) (f ∘ b.2)

def join (d : α × α) (b : Block α k) : Block α (k+1) :=
  (Fin.cons d.1 b.1,Fin.cons d.2 b.2)

theorem word_zero (f : α → I) (b : Block α 0) : word f b = 1 := by
  simp [word,Exterior.signal]

theorem word_join (f : α → I) (d : α × α) (b : Block α k) :
    word f (join d b) = atom f d * word f b := by
  simp only [word,Exterior.signal,join,Fin.prod_univ_succ,Function.comp_apply,Fin.cons_zero,
    Fin.cons_succ,atom]

theorem word_inv (f : α → I) (b : Block α k) : word f b.swap = (word f b)⁻¹ := by
  simp only [word,Exterior.signal,← prod_inv_distrib,inv_div,Prod.fst_swap,Prod.snd_swap]

theorem atom_inv (f : α → I) (d : α × α) : atom f d.swap = (atom f d)⁻¹ := by
  rw [atom,atom,inv_div]
  rfl

variable [Fintype α]

theorem expect_pair {β : Type} [Fintype β] (F : α × β → ℝ) :
    (𝔼 d, F d) = 𝔼 a, 𝔼 b, F (a,b) := by
  rw [← univ_product_univ,expect_product]

theorem expect_join (F : Block α (k+1) → ℝ) :
    (𝔼 b, F b) = 𝔼 d : α × α, 𝔼 b, F (join d b) := by
  let e : (α × α) × Block α k ≃ Block α (k+1) :=
    (Equiv.prodProdProdComm _ _ _ _).trans
      (Equiv.prodCongr (Fin.consEquiv (fun _ => α)) (Fin.consEquiv (fun _ => α)))
  exact (Fintype.expect_equiv e (fun db => F (e db)) F (fun _ => rfl)).symm.trans
    (expect_pair _)

theorem expect_word (f : α → I) (k : ℕ) (F : Charge I → ℝ) :
    (𝔼 d : α × α, 𝔼 b : Block α k, F (atom f d * word f b)) =
      𝔼 b : Block α (k+1), F (word f b) := by
  rw [expect_join]
  simp only [word_join]

theorem expect_word_div (f : α → I) (k : ℕ) (F : Charge I → ℝ) :
    (𝔼 d : α × α, 𝔼 b : Block α k, F (atom f d / word f b)) =
      𝔼 b : Block α (k+1), F (word f b) := by
  rw [← expect_word]
  refine expect_congr rfl fun d _ => Fintype.expect_equiv (Equiv.prodComm _ _) _ _ fun b => ?_
  rw [Equiv.prodComm_apply,word_inv,div_eq_mul_inv]

theorem expect_atoms (f : α → I) (F : Charge I → ℝ) :
    (𝔼 d : α × α, 𝔼 e : α × α, F (atom f d * atom f e)) = 𝔼 b : Block α 2, F (word f b) := by
  rw [← expect_word f 1]
  refine expect_congr rfl fun d _ => ?_
  rw [← expect_word f 0 (fun a => F (atom f d * a))]
  simp only [word_zero,mul_one,Fintype.expect_const]

theorem expect_atoms_div (f : α → I) (F : Charge I → ℝ) :
    (𝔼 d : α × α, 𝔼 e : α × α, F (atom f d / atom f e)) = 𝔼 b : Block α 2, F (word f b) := by
  rw [← expect_atoms]
  refine expect_congr rfl fun d _ => Fintype.expect_equiv (Equiv.prodComm _ _) _ _ fun e => ?_
  rw [Equiv.prodComm_apply,atom_inv,div_eq_mul_inv]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Panel
end
