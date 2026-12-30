module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Refinement.Tested
import Mathlib.Tactic.Tauto

/-! Unused indices are convenient for taking Boolean complements.
Discarding their contribution leaves every measured four-term value
unchanged, and the strip operators preserve that independence. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Refinement

open Finset
open Refined.Valuation

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] [Fintype ι] [Fintype κ]
    {U A B S T : Finset ι} {p : Grid ι} {π : κ → ι} {f : Finset ι → ℝ} {g : Finset κ → ℝ}

open Refined.Parity
open UniqueCFT.Entropy.PulseWord.Algebra

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Finset ι → VonNeumannAlgebra H} {N : Finset κ → VonNeumannAlgebra H}
    {x Ω : H} {wide : ι → ι → Prop} {far : κ → κ → Prop}

variable {X : Finset ι}

def Ignores {α : Type*} (X : Finset ι) (f : Finset ι → α) : Prop :=
  ∀ S, f (S ∩ X) = f S

def restrict (X : Finset ι) (f : Finset ι → ℝ) (S : Finset ι) := f (S ∩ X)

omit [Fintype ι] in
theorem ignores_restrict (X : Finset ι) (f : Finset ι → ℝ) : Ignores X (restrict X f) := by
  intro S
  simp only [restrict,inter_assoc,inter_self]

omit [Fintype ι] in
theorem Ignores.eq {α : Type*} {f : Finset ι → α} (h : Ignores X f) (he : S ∩ X = T ∩ X) :
    f S = f T := (h S).symm.trans ((congrArg f he).trans (h T))

omit [Fintype ι] in
theorem Ignores.strip (h : Ignores X f) (a : Strips ι) : Ignores X (a.project f) := by
  intro S
  have hl (k : ℕ) : f (a.level k (S ∩ X)) = f (a.level k S) := by
    apply h.eq
    ext i
    simp only [Strips.level,mem_inter,mem_filter]
    tauto
  have ht (k : ℕ) : f (a.two k (S ∩ X)) = f (a.two k S) := by
    apply h.eq
    ext i
    simp only [a.two_filter,mem_inter,mem_filter]
    tauto
  simp only [Strips.project,hl,ht]

omit [Fintype ι] in
theorem Ignores.energy (h : Ignores X f) (p : Grid ι) : Ignores X (p.energy f) := by
  intro S
  rw [Grid.energy,Pi.sub_apply,Pi.sub_apply,h,Grid.project,
    ((h.strip p.z).strip p.y).strip p.x]

theorem Ignores.edge (h : Ignores X f) : Ignores X (Valuation.edge f) := by
  intro S
  have hc : f (S ∩ X)ᶜ = f Sᶜ := by
    apply h.eq
    ext i
    simp only [mem_inter,mem_compl]
    tauto
  rw [edge_eq,edge_eq,h,hc]

omit [Fintype ι] in
theorem Ignores.observed (h : Ignores X M) (x : H) (U A B : Finset ι) :
    Valuation.observed M x (U ∩ X) (A ∩ X) (B ∩ X) = Valuation.observed M x U A B := by
  rw [Valuation.observed,Valuation.observed,← union_inter_distrib_right,h,h,h]

omit [Fintype ι] in
theorem Ignores.cost (h : Ignores X M) (x Ω : H) : Ignores X (Parity.cost M x Ω) := by
  intro S
  rw [Parity.cost,h]
  rfl

theorem Ignores.tested (h : Ignores X M) (t : Tested M x Ω wide f) :
    Tested M x Ω wide (restrict X f) := by
  refine ⟨t.base,t.unit,?_⟩
  intro U A B c
  have hc : Valuation.Cut wide (fun _ => True) (U ∩ X) (A ∩ X) (B ∩ X) :=
    ⟨trivial,c.left.mono inter_subset_left inter_subset_left,
      c.right.mono inter_subset_left inter_subset_left,fun _ i _ j =>
        c.apart _ (mem_inter.mp i).1 _ (mem_inter.mp j).1⟩
  refine ⟨?_,(t.reads c).2⟩
  have he := (t.reads hc).1
  rw [Represents,changeAt,h.observed,h.observed] at he
  rw [Represents,changeAt]
  have hw (S : Finset ι) := h.cost x Ω S
  simp only [four,restrict,← union_inter_distrib_right,hw] at he ⊢
  exact he

theorem Ignores.single (h : Ignores X M) (hf : Ignores X f)
    (p : Grid ι) (x Ω : H) : Ignores X (Parity.single M x Ω p f) := by
  have hh : Ignores X (p.energy f - Parity.cost M x Ω) := by
    intro S
    rw [Pi.sub_apply,Pi.sub_apply,hf.energy p,h.cost x Ω]
  intro S
  rw [Parity.single,corrected,corrected,hh.edge,h.cost x Ω]
  simp only [Pi.sub_apply,outerInfo]
  rw [h]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Refinement
