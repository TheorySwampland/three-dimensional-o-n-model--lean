module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Refinement.Support
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Tauto

/-! Separate the contribution outside a window before taking the difference of complementary readings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal

open Finset
open Refined.Valuation (Grid corrected corrected_eq edge_eq four observed)
open Refined.Parity (Far Tested cost changeAt single outerInfo)
open Refined.Refinement (Ignores)
open UniqueCFT.Entropy.PulseWord.Algebra (chargeAt)
open scoped ENNReal

variable {ι : Type*} [DecidableEq ι] [Fintype ι] {F E W L : Finset ι} {q : Grid ι}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Finset ι → VonNeumannAlgebra H} {x Ω : H} {wide : ι → ι → Prop}
    {f : Finset ι → ℝ}

def gain (M : Finset ι → VonNeumannAlgebra H) (x Ω : H) (A B C : Finset ι) :=
  (chargeAt x (M A) (M B) (M C)).toReal - (chargeAt Ω (M A) (M B) (M C)).toReal

theorem increment (t : Tested M x Ω wide f) (he : F ⊆ E) (hw : E \ F ⊆ W)
    (hd : Far wide q (F \ W) (E \ F)) :
    q.energy f E - q.energy f F =
      q.energy f (W ∩ E) - q.energy f (W ∩ F) -
        gain M x Ω (W ∩ F) (W ∩ E) (F \ W) -
        (cost M x Ω (W ∩ E) - cost M x Ω (W ∩ F)) + (cost M x Ω E - cost M x Ω F) := by
  have h₁ : W ∩ F ∪ F \ W = F := by
    ext i
    simp only [mem_inter,mem_union,mem_sdiff]
    tauto
  have h₂ : W ∩ F ∪ E \ F = W ∩ E := by
    ext i
    have ha : i ∈ F → i ∈ E := fun h => he h
    have hb : i ∈ E → i ∉ F → i ∈ W := fun h k => hw (mem_sdiff.mpr ⟨h,k⟩)
    simp only [mem_inter,mem_union,mem_sdiff]
    tauto
  have h₃ : F ∪ E \ F = E := by
    ext i
    have ha : i ∈ F → i ∈ E := fun h => he h
    simp only [mem_union,mem_sdiff]
    tauto
  have h := (t.reads (U := W ∩ F) (A := F \ W) (B := E \ F)
    ⟨trivial,disjoint_left.mpr fun _ h k => (mem_sdiff.mp k).2 (mem_inter.mp h).1,
      disjoint_left.mpr fun _ h k => (mem_sdiff.mp k).2 (mem_inter.mp h).2,
      fun i hi j hj => (hd i hi j hj).1⟩).1
  have hu := (q.four_energy (U := W ∩ F) f (fun i hi j hj => (hd i hi j hj).2)).trans h
  simp only [four,changeAt,observed,h₁,h₂,h₃] at hu
  rw [gain]
  linarith only [hu]

omit [Fintype ι] in
theorem opposed (he : F ⊆ E) (hl : E ⊆ L) (hw : W ⊆ L) :
    (L \ F) \ (L \ E) = E \ F ∧
    W ∩ (L \ F) = W \ F ∧ W ∩ (L \ E) = W \ E ∧
    (L \ E) \ W = (L \ W) \ E := by
  refine ⟨?_,?_,?_,?_⟩ <;> ext i <;>
    have ha : i ∈ F → i ∈ E := fun h => he h <;>
    have hb : i ∈ E → i ∈ L := fun h => hl h <;>
    have hc : i ∈ W → i ∈ L := fun h => hw h <;>
    simp only [mem_sdiff,mem_inter] <;> tauto

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal
end
